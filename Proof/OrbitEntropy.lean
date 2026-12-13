import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.Powerset
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SpacedPolynomials

/- Entropy inequalities for sums of independent fair switches.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real
noncomputable section

def phi (x : ℝ) : ℝ := x * log x
def mix (x y : ℝ) : ℝ := phi (x+y) - phi x - phi y

@[simp] theorem phi_zero : phi 0 = 0 := by simp [phi]
@[simp] theorem mix_zero (x : ℝ) : mix x 0 = 0 := by simp [mix]
@[simp] theorem zero_mix (x : ℝ) : mix 0 x = 0 := by simp [mix]

theorem tangent {x r : ℝ} (hx : 0 ≤ x) (hr : 0 < r) :
    x * log r + x - r ≤ phi x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [hr.le]
  have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos hr hx)) hx.le
  rw [log_div hr.ne' hx.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at h
  unfold phi
  linarith

theorem mix_bound {x y p q : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 < p) (hq : 0 < q) (hs : p + q = 1) :
    mix x y ≤ -(x * log p + y * log q) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have hx' : x = 0 := by linarith
    have hy' : y = 0 := by linarith
    simp [hx', hy']
  have a := tangent hx (mul_pos h hp)
  have b := tangent hy (mul_pos h hq)
  rw [log_mul h.ne' hp.ne'] at a
  rw [log_mul h.ne' hq.ne'] at b
  unfold mix phi
  unfold phi at a b
  linarith [congrArg (fun r : ℝ => (x+y) * r) hs]

theorem mix_eq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    mix x y = -(x * log (x/(x+y)) + y * log (y/(x+y))) := by
  have h := (add_pos hx hy).ne'
  rw [log_div hx.ne' h, log_div hy.ne' h]
  unfold mix phi
  ring

theorem mix_add {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    mix a b + mix c d ≤ mix (a+c) (b+d) := by
  rcases (add_nonneg ha hc).eq_or_lt with h | h
  · have ha' : a = 0 := by linarith
    have hc' : c = 0 := by linarith
    simp [ha',hc']
  rcases (add_nonneg hb hd).eq_or_lt with g | g
  · have hb' : b = 0 := by linarith
    have hd' : d = 0 := by linarith
    simp [hb',hd']
  have w := add_pos h g
  have hp := div_pos h w
  have hq := div_pos g w
  have hsum : (a+c)/(a+c+(b+d)) + (b+d)/(a+c+(b+d)) = 1 := by
    rw [← add_div, div_self w.ne']
  rw [mix_eq h g]
  linarith [mix_bound ha hb hp hq hsum, mix_bound hc hd hp hq hsum]

theorem mix_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    mix a b ≤ (a+b)*log 2 := by
  have h : (0:ℝ) < 1 / 2 := by norm_num
  have t := mix_bound ha hb h h (by norm_num)
  rw [one_div,log_inv] at t
  linarith

theorem mix_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ mix a b := by
  simpa using mix_add ha le_rfl le_rfl hb

variable {M : Type*} [DecidableEq M]

def cost (A : Multiset M) : ℝ := ∑ x ∈ A.toFinset, phi (A.count x)
def entropy (A : Multiset M) : ℝ := log A.card - cost A / A.card

theorem cost_on (A : Multiset M) (S : Finset M) (h : A.toFinset ⊆ S) :
    cost A = ∑ x ∈ S, phi (A.count x) := by
  apply Finset.sum_subset h
  intro i _ hi
  rw [Multiset.count_eq_zero.mpr (by simpa using hi),Nat.cast_zero,phi_zero]

theorem cost_map {f : M → M} (h : Function.Injective f) (A : Multiset M) :
    cost (A.map f) = cost A := by
  unfold cost
  rw [Multiset.toFinset_map, Finset.sum_image h.injOn]
  exact Finset.sum_congr rfl fun x hx => by
    rw [Multiset.count_map_eq_count f A h.injOn x (by simpa using hx)]

theorem entropy_map {f : M → M} (h : Function.Injective f) (A : Multiset M) :
    entropy (A.map f) = entropy A := by
  rw [entropy, entropy, Multiset.card_map, cost_map h]

theorem entropy_nodup {A : Multiset M} (h : A.Nodup) : entropy A = log A.card := by
  have e : cost A = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Multiset.nodup_iff_count_eq_one.mp h x (by simpa using hx)]
    simp [phi]
  simp [entropy, e]

def cross (A B : Multiset M) := cost (A+B) - cost A - cost B

theorem cross_on (A B : Multiset M) (S : Finset M)
    (h : A.toFinset ⊆ S) (k : B.toFinset ⊆ S) :
    cross A B = ∑ x ∈ S, mix (A.count x) (B.count x) := by
  have t : (A+B).toFinset ⊆ S := by
    rw [Multiset.toFinset_add]
    exact Finset.union_subset h k
  rw [cross, cost_on _ S t, cost_on _ S h, cost_on _ S k, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  simp only [mix, Multiset.count_add, Nat.cast_add]

theorem cross_nonneg (A B : Multiset M) : 0 ≤ cross A B := by
  rw [cross_on A B _ Finset.subset_union_left Finset.subset_union_right]
  exact Finset.sum_nonneg fun _ _ => mix_nonneg (by positivity) (by positivity)

theorem cross_le (A B : Multiset M) :
    cross A B ≤ ((A.card : ℝ)+B.card) * log 2 := by
  let S := A.toFinset ∪ B.toFinset
  have h : A.toFinset ⊆ S := Finset.subset_union_left
  have k : B.toFinset ⊆ S := Finset.subset_union_right
  have a : ∑ i ∈ S, (A.count i : ℝ) = A.card := by
    exact_mod_cast Multiset.sum_count_eq_card (m:=A) (s:=S) (fun _ hx => h (by simpa using hx))
  have b : ∑ i ∈ S, (B.count i : ℝ) = B.card := by
    exact_mod_cast Multiset.sum_count_eq_card (m:=B) (s:=S) (fun _ hx => k (by simpa using hx))
  rw [cross_on _ _ _ h k]
  calc
    _ ≤ ∑ i ∈ S, ((A.count i : ℝ)+B.count i) * log 2 :=
        Finset.sum_le_sum fun _ _ => mix_le (by positivity) (by positivity)
    _ = _ := by rw [← Finset.sum_mul,Finset.sum_add_distrib,a,b]

theorem cross_add (A B C D : Multiset M) :
    cross A B + cross C D ≤ cross (A+C) (B+D) := by
  let S := (A.toFinset ∪ C.toFinset) ∪ (B.toFinset ∪ D.toFinset)
  have ac : A.toFinset ∪ C.toFinset ⊆ S := Finset.subset_union_left
  have bd : B.toFinset ∪ D.toFinset ⊆ S := Finset.subset_union_right
  rw [cross_on A B S (Finset.subset_union_left.trans ac) (Finset.subset_union_left.trans bd),
    cross_on C D S (Finset.subset_union_right.trans ac) (Finset.subset_union_right.trans bd),
    cross_on (A+C) (B+D) S (by rwa [Multiset.toFinset_add]) (by rwa [Multiset.toFinset_add]),
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Multiset.count_add, Nat.cast_add]
  exact mix_add (by positivity) (by positivity) (by positivity) (by positivity)

theorem cross_map {f : M → M} (h : Function.Injective f) (A B : Multiset M) :
    cross (A.map f) (B.map f) = cross A B := by
  rw [cross, ← Multiset.map_add, cost_map h, cost_map h, cost_map h, cross]

variable [AddCommGroup M]

def move (a : M) (A : Multiset M) := A.map (a + ·)
def flip (a : M) (A : Multiset M) := A + move a A

omit [DecidableEq M] in
theorem flip_card (a : M) (A : Multiset M) : (flip a A).card = 2 * A.card := by
  simp [flip,move,two_mul]

theorem flip_info (a : M) {A : Multiset M} (h : 0 < A.card) :
    entropy (flip a A) - entropy A = log 2 - cross A (move a A) / (2 * A.card) := by
  have hn : (0:ℝ) < A.card := by exact_mod_cast h
  have e : cost (move a A) = cost A := cost_map (add_right_injective a) A
  unfold entropy
  rw [flip_card, Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) hn.ne', cross,e]
  unfold flip
  field_simp
  ring

theorem flip_bounds (a : M) {A : Multiset M} (h : 0 < A.card) :
    0 ≤ entropy (flip a A) - entropy A ∧ entropy (flip a A) - entropy A ≤ log 2 := by
  have hn : (0:ℝ) < A.card := by exact_mod_cast h
  rw [flip_info _ h]
  constructor
  · have hc := cross_le A (move a A)
    simp only [move,Multiset.card_map] at hc
    apply sub_nonneg.mpr
    apply (div_le_iff₀ (by positivity)).mpr
    unfold move
    linarith
  · exact sub_le_self _ (div_nonneg (cross_nonneg _ _) (by positivity))

theorem flip_decrease (a b : M) {A : Multiset M} (h : 0 < A.card) :
    entropy (flip a (flip b A)) - entropy (flip b A) ≤ entropy (flip a A) - entropy A := by
  have hn : (0:ℝ) < A.card := by exact_mod_cast h
  have hb : 0 < (flip b A).card := by rw [flip_card]; positivity
  have ee : move a (flip b A) = move a A + move b (move a A) := by
    simp only [move,flip,Multiset.map_add,Multiset.map_map]
    congr 2
    exact funext fun _ => add_left_comm _ _ _
  have cm : cross (move b A) (move b (move a A)) = cross A (move a A) :=
    cross_map (add_right_injective b) _ _
  have wt := cross_add A (move a A) (move b A) (move b (move a A))
  rw [cm] at wt
  rw [flip_info _ hb,flip_info _ h,flip_card,Nat.cast_mul,Nat.cast_ofNat,ee]
  apply sub_le_sub_left
  unfold flip
  field_simp
  linarith

variable {G : Type*}

def values (f : G → M) (B : Multiset G) : Multiset M :=
  B.powerset.map (fun S => (S.map f).sum)

omit [DecidableEq M] in
theorem values_card (f : G → M) (B : Multiset G) : (values f B).card = 2 ^ B.card := by
  simp [values,Multiset.card_powerset]

omit [DecidableEq M] in
theorem values_pos (f : G → M) (B : Multiset G) : 0 < (values f B).card := by
  rw [values_card]
  positivity

omit [DecidableEq M] in
@[simp] theorem values_empty (f : G → M) : values f 0 = {0} := by simp [values]

omit [DecidableEq M] in
theorem values_cons (f : G → M) (u : G) (B : Multiset G) :
    values f (u ::ₘ B) = flip (f u) (values f B) := by
  simp [values,flip,move,Multiset.powerset_cons,Multiset.map_add,Multiset.map_map]

def info (f : G → M) (B : Multiset G) := entropy (values f B)

theorem info_dissociated (f : G → M) (B : Multiset G) (h : (values f B).Nodup) :
    info f B = B.card * log 2 := by
  rw [info, entropy_nodup h,values_card,Nat.cast_pow,Nat.cast_ofNat,log_pow]

theorem info_empty (f : G → M) : info f 0 = 0 := by
  simp [info, entropy, cost, phi]

theorem info_bounds (f : G → M) (B : Multiset G) (u : G) :
    0 ≤ info f (u ::ₘ B) - info f B ∧ info f (u ::ₘ B) - info f B ≤ log 2 := by
  unfold info
  rw [values_cons]
  exact flip_bounds _ (values_pos _ _)

theorem info_decrease (f : G → M) (A B : Multiset G) (u : G) :
    info f (u ::ₘ (A+B)) - info f (A+B) ≤ info f (u ::ₘ A) - info f A := by
  induction B using Multiset.induction_on with
  | empty => simp
  | @cons v B ih =>
    apply le_trans _ ih
    rw [add_comm A,Multiset.cons_add, add_comm B A]
    unfold info
    rw [values_cons,values_cons,values_cons]
    exact flip_decrease (f u) (f v) (values_pos _ _)

variable [AddCommGroup G]

def shift (z : G) (A : Multiset G) := A.map (z + ·)

theorem info_shift (f : G → M) (z : G) (T : M ≃+ M) (hf : ∀ u, f (z+u) = T (f u))
    (A : Multiset G) : info f (shift z A) = info f A := by
  have eq : values f (shift z A) = (values f A).map T := by
    induction A using Multiset.induction_on with
    | empty => simp [shift]
    | @cons u A ih =>
      have e : shift z (u ::ₘ A) = (z+u) ::ₘ shift z A := Multiset.map_cons _ _ _
      rw [e,values_cons,values_cons,ih,hf]
      simp [flip,move,Multiset.map_add,Multiset.map_map]
  rw [info,info,eq,entropy_map T.injective]

end
end OrbitEntropy

/- Finite entropy bounds with multiplicity. No ordering compatibility is needed.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real
noncomputable section

variable {G : Type*} [AddCommGroup G]
variable (F : Multiset G → ℝ)

def gain (x : G) (A : Multiset G) := F (x ::ₘ A) - F A

structure Diminishing : Prop where
  empty : F 0 = 0
  bounds : ∀ A x, 0 ≤ gain F x A ∧ gain F x A ≤ log 2
  decrease : ∀ A B x, gain F x (A+B) ≤ gain F x A
  invariant : ∀ z A, F (shift z A) = F A

theorem gain_translate (h : Diminishing F) (z : G) (A : Multiset G) :
    gain F z (shift z A) = gain F 0 A := by
  have e : shift z (0 ::ₘ A) = z ::ₘ shift z A := by simp [shift]
  rw [gain,← e,h.invariant,h.invariant,gain]

theorem composite_shift (u z : G) (A : Multiset G) :
    shift u (shift z A) = shift (u+z) A := by
  simp [shift,Multiset.map_map,add_assoc]

variable [LinearOrder G]

def prev (B : Finset G) (u : G) : Multiset G := (B.filter (· < u)).val

omit [AddCommGroup G] in
theorem sum_gain (A : Multiset G) (B : Finset G) :
    ∑ u ∈ B, gain F u (A + prev B u) = F (A + B.val) - F A := by
  induction B using Finset.induction_on_max with
  | empty => simp
  | insert x B h ih =>
    have nx : x ∉ B := fun hx => (lt_irrefl x) (h x hx)
    have px : prev (insert x B) x = B.val := by
      simp only [prev, Finset.filter_insert,lt_self_iff_false, if_false]
      rw [Finset.filter_true_of_mem h]
    have pe : ∀ u ∈ B, prev (insert x B) u = prev B u := by
      intro u hu
      simp [prev,Finset.filter_insert, (not_lt.mpr (h u hu).le)]
    rw [Finset.sum_insert nx,px,Finset.sum_congr (s₂:=B) rfl (fun u hu => by rw [pe u hu]),ih,
        Finset.insert_val_of_notMem nx,add_comm A (x ::ₘ B.val),Multiset.cons_add,
        add_comm B.val A,gain]
    ring

/-- Box cardinality times the averaged gain at the origin. -/
def score (B : Finset G) (A : Multiset G) :=
  ∑ u ∈ B, gain F u (shift u A + prev B u)

theorem score_empty (h : Diminishing F) (B : Finset G) : score F B 0 = F B.val := by
  simpa [score,shift,h.empty] using sum_gain F 0 B

theorem score_le (h : Diminishing F) (B : Finset G) (A : Multiset G) :
    score F B A ≤ (B.card : ℝ) * gain F 0 A := by
  have t := Finset.sum_le_card_nsmul B (fun u => gain F u (shift u A + prev B u))
    (gain F 0 A) (fun u _ => le_trans (h.decrease _ _ _) (gain_translate F h u A).le)
  simpa [score,nsmul_eq_mul] using t

/-- Cost to one member of a translated family of switches. -/
def debit (B : Finset G) (A : Multiset G) (u t : G) :=
  gain F u (shift t A + prev B u) - gain F u (t ::ₘ shift t A + prev B u)

theorem debit_nonneg (h : Diminishing F) (B : Finset G) (A : Multiset G) (u t : G) :
    0 ≤ debit F B A u t := by
  unfold debit
  apply sub_nonneg.mpr
  simpa only [add_comm _ ({t} : Multiset G),Multiset.singleton_add,Multiset.cons_add] using
    h.decrease (shift t A + prev B u) {t} u

theorem sum_debit (h : Diminishing F) (B : Finset G) (A : Multiset G) (t : G) :
    ∑ u ∈ B, debit F B A u t ≤ log 2 := by
  unfold debit
  rw [Finset.sum_sub_distrib,sum_gain,sum_gain,Multiset.cons_add]
  have z := (h.bounds (shift t A) t).2
  have w := (h.bounds (shift t A + B.val) t).1
  unfold gain at z w
  linarith

theorem score_sub (B : Finset G) (A : Multiset G) (z : G) :
    score F B (shift z A) - score F B (z ::ₘ shift z A) =
      ∑ u ∈ B, debit F B A u (u+z) := by
  unfold score debit
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have e : shift u (z ::ₘ shift z A) = (u+z) ::ₘ shift (u+z) A := by
    rw [← composite_shift]
    exact Multiset.map_cons _ _ _
  rw [e,composite_shift]

/-- Averaging over positions of small point mass. The set T contains B + W. -/
theorem weighted_loss (h : Diminishing F) (B W T : Finset G)
    (ht : ∀ u ∈ B, ∀ z ∈ W, u+z ∈ T) (A : Multiset G)
    (p : G → ℝ) (r : ℝ) (hr : 0 ≤ r) (hp : ∀ z ∈ W, p z ≤ r) :
    ∑ z ∈ W, p z * (score F B (shift z A) - score F B (z ::ₘ shift z A))
      ≤ r * (T.card : ℝ) * log 2 := by
  have E (u : G) (hu : u ∈ B) :
      ∑ z ∈ W, p z * debit F B A u (u+z) ≤ r * ∑ t ∈ T, debit F B A u t := by
    calc
      _ ≤ ∑ z ∈ W, r * debit F B A u (u+z) :=
         Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_right (hp z hz) (debit_nonneg F h B A _ _)
      _ = r * ∑ t ∈ W.image (u+·), debit F B A u t := by
        rw [← Finset.mul_sum, Finset.sum_image (add_right_injective u).injOn]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hr
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro t hmem
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hmem
          exact ht u hu z hz
        · intro t _ _
          exact debit_nonneg F h B A _ _
  simp only [score_sub, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply le_trans (Finset.sum_le_sum E)
  rw [← Finset.mul_sum, Finset.sum_comm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr
  simpa only [nsmul_eq_mul] using
    Finset.sum_le_card_nsmul T (fun t => ∑ u ∈ B, debit F B A u t)
      (log 2) (fun t _ => sum_debit F h B A t)

variable {M : Type*} [DecidableEq M] [AddCommGroup M]

omit [LinearOrder G] in
theorem orbit_diminishing (f : G → M)
    (ha : ∀ z, ∃ T : M ≃+ M, ∀ u, f (z+u) = T (f u)) : Diminishing (info f) where
  empty := info_empty f
  bounds := info_bounds f
  decrease := info_decrease f
  invariant z A := by
    obtain ⟨T,ht⟩ := ha z
    exact info_shift f z T ht A

theorem finite_orbit_loss (f : G → M)
    (ha : ∀ z, ∃ T : M ≃+ M, ∀ u, f (z+u) = T (f u)) (B W T : Finset G)
    (ht : ∀ u ∈ B, ∀ z ∈ W, u+z ∈ T) (A : Multiset G)
    (p : G → ℝ) (r : ℝ) (hr : 0 ≤ r) (hp : ∀ z ∈ W, p z ≤ r) :
    ∑ z ∈ W, p z * (score (info f) B (shift z A) - score (info f) B (z ::ₘ shift z A))
      ≤ r * (T.card : ℝ) * log 2 :=
  weighted_loss _ (orbit_diminishing f ha) B W T ht A p r hr hp

end
end OrbitEntropy

/- The order of switches matters for the pair law, though the sum of their
   values is invariant under reordering. All expectations here are finite sums.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real
noncomputable section

variable {G : Type*} [AddCommGroup G]
abbrev Test (G : Type*) := G → Multiset G → ℝ

/-- At each later occurrence y report y-x and the subsequent sites relative to y. -/
def fromSite (k : Test G) (x : G) : List G → ℝ
  | [] => 0
  | y :: ys => k ((-x)+y) (shift (-y) (ys : Multiset G)) + fromSite k x ys

/-- Sum over all pairs of distinct times in chronological order. -/
def pairs (k : Test G) : List G → ℝ
  | [] => 0
  | x :: xs => fromSite k x xs + pairs k xs

theorem shift_zero (A : Multiset G) : shift 0 A = A := by simp [shift]

variable [LinearOrder G]

def diff (F : Multiset G → ℝ) (B : Finset G) : Test G :=
    fun z A => score F B (shift z A) - score F B (z ::ₘ shift z A)

theorem fromSite_tel (F : Multiset G → ℝ) (B : Finset G) (x : G) (xs : List G) :
    fromSite (diff F B) x xs = score F B 0 - score F B (shift (-x) (xs : Multiset G)) := by
  induction xs with
  | nil => simp [fromSite,shift]
  | cons y ys ih =>
    rw [fromSite,ih,diff,composite_shift,add_assoc,add_neg_cancel,add_zero]
    have e : shift (-x) ((y :: ys : List G) : Multiset G) =
        (-x+y) ::ₘ shift (-x) (ys : Multiset G) := by simp [shift]
    rw [e]
    ring

theorem entropy_path (F : Multiset G → ℝ) (h : Diminishing F) (B : Finset G)
    (xs : List G) :
    xs.length * F B.val ≤ B.card * F (xs : Multiset G) + pairs (diff F B) xs := by
  induction xs with
  | nil => simp [pairs,h.empty]
  | cons x xs ih =>
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,pairs,fromSite_tel,score_empty _ h]
    have z := score_le F h B (shift (-x) (xs : Multiset G))
    rw [← gain_translate F h x,composite_shift,add_neg_cancel,shift_zero] at z
    unfold gain at z
    change ((xs.length : ℝ)+1) * F B.val ≤
      B.card * F (x ::ₘ (xs : Multiset G)) + _
    linarith

/-- A fibre of a joint measure on ordered pairs of occurrences and relative tails.
    The mass of a fibre is included in p, so p need not sum to one. -/
structure Fibre (B : Finset G) where
  tail : Multiset G
  W : Finset G
  T : Finset G
  cover : ∀ u ∈ B, ∀ z ∈ W, u+z ∈ T
  p : G → ℝ
  r : ℝ
  nonneg : 0 ≤ r
  pts : ∀ z ∈ W, p z ≤ r

variable {B : Finset G}

def Fibre.cost (a : Fibre B) : ℝ := a.r * (a.T.card : ℝ)
def Fibre.apply (a : Fibre B) (k : Test G) : ℝ := ∑ z ∈ a.W, a.p z * k z a.tail

theorem Fibre.bound (a : Fibre B) (F : Multiset G → ℝ) (h : Diminishing F) :
    a.apply (diff F B) ≤ a.cost * log 2 :=
  weighted_loss F h B a.W a.T a.cover a.tail a.p a.r a.nonneg a.pts

variable {Ω ι : Type*}

/-- Testable condition on pair positions and tails only. -/
def Disintegration (S : Finset Ω) (p : Ω → ℝ) (path : Ω → List G)
    (C : Finset ι) (D : ι → Fibre B) : Prop :=
  ∀ k : Test G, ∑ w ∈ S, p w * pairs k (path w) = ∑ i ∈ C, (D i).apply k

theorem transfer (F : Multiset G → ℝ) (h : Diminishing F)
    (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ w ∈ S, 0 ≤ p w) (path : Ω → List G)
    (C : Finset ι) (D : ι → Fibre B) (hd : Disintegration S p path C D) :
    (∑ w ∈ S, p w * (path w).length) * F B.val ≤
      B.card * (∑ w ∈ S, p w * F (path w : Multiset G)) +
      (∑ i ∈ C, (D i).cost) * log 2 := by
  calc
    _ ≤ ∑ w ∈ S, ((B.card : ℝ) * (p w * F (path w : Multiset G)) +
          p w * pairs (diff F B) (path w)) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro w hw
      linarith [mul_le_mul_of_nonneg_left (entropy_path F h B (path w)) (hp w hw)]
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,hd (diff F B),Finset.sum_mul]
      exact add_le_add (le_refl _) (Finset.sum_le_sum (fun i _ => (D i).bound F h))

variable {M : Type*} [DecidableEq M] [AddCommGroup M]

/-- Concrete Shannon version. Every site is an automorphic translate.
    There is no independence hypothesis on the sites along the sampled path. -/
theorem binary_transfer (f : G → M)
    (ha : ∀ z, ∃ T : M ≃+ M, ∀ u, f (z+u) = T (f u))
    (hb : B.Nonempty) (hi : (values f B.val).Nodup)
    (S : Finset Ω) (p : Ω → ℝ) (hp : ∀ w ∈ S, 0 ≤ p w) (path : Ω → List G)
    (C : Finset ι) (D : ι → Fibre B) (hd : Disintegration S p path C D)
    (hc : 2 * ∑ i ∈ C, (D i).cost ≤ (B.card : ℝ) * ∑ w ∈ S, p w * (path w).length) :
    (∑ w ∈ S, p w * (path w).length) * (log 2 / 2) ≤
      ∑ w ∈ S, p w * entropy (values f (path w : Multiset G)) := by
  have t := transfer (info f) (orbit_diminishing f ha) S p hp path C D hd
  rw [info_dissociated f _ hi] at t
  change (∑ w ∈ S, p w * (path w).length) * ((B.card : ℝ) * log 2) ≤
    B.card * (∑ w ∈ S, p w * entropy (values f (path w : Multiset G))) + _ at t
  have hpos : (0 : ℝ) < B.card := by exact_mod_cast Finset.card_pos.mpr hb
  apply le_of_mul_le_mul_left _ hpos
  linarith [mul_le_mul_of_nonneg_right hc (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end
end OrbitEntropy

/- Three independent binomial coordinates. The estimate is finite at every horizon.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real
noncomputable section

def atom (k m : ℕ) : ℝ := (Nat.choose k m : ℝ) / 2^k
def peak (k : ℕ) : ℝ := atom k (k / 2)

theorem atom_nonneg (k m : ℕ) : 0 ≤ atom k m := by unfold atom; positivity

theorem atom_bound (k m : ℕ) : atom k m ≤ peak k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast Nat.choose_le_middle m k

theorem peak_nonneg (k : ℕ) : 0 ≤ peak k := atom_nonneg _ _

theorem cube_bound (k a b c : ℕ) : atom k a * atom k b * atom k c ≤ (peak k)^3 := by
  rw [pow_succ, sq]
  exact mul_le_mul (mul_le_mul (atom_bound k a) (atom_bound k b) (atom_nonneg _ _) (peak_nonneg k))
    (atom_bound k c) (atom_nonneg _ _) (mul_nonneg (peak_nonneg k) (peak_nonneg k))

@[simp] theorem peak_zero : peak 0 = 1 := by norm_num [peak,atom]

@[simp] theorem peak_one : peak 1 = 1/2 := by norm_num [peak,atom]

theorem peak_step (m : ℕ) :
    (2 * (m:ℝ) + 2) * peak (2*m+1) = (2 * m + 1) * peak (2*m) := by
  have a : (2*m+1) * Nat.choose (2*m) m = Nat.choose (2*m+1) m * (m+1) := by
    rw [Nat.add_one_mul_choose_eq]
    exact congrArg (· * (m+1)) (Nat.choose_symm_of_eq_add (by omega))
  have b : (2*(m:ℝ)+1) * Nat.choose (2*m) m =
      (Nat.choose (2*m+1) m:ℝ) * (m+1) := by exact_mod_cast a
  unfold peak atom
  rw [show (2*m+1)/2 = m by omega,show 2*m/2=m by omega,pow_succ]
  field_simp
  linarith

theorem peak_same (m : ℕ) : peak (2*m+2) = peak (2*m+1) := by
  unfold peak atom
  have a : Nat.choose (2*m+2) (m+1) = 2 * Nat.choose (2*m+1) m := by
    rw [Nat.choose_succ_succ' (2*m+1) m,
        Nat.choose_symm_of_eq_add (n:=2*m+1) (a:=m+1) (b:=m) (by omega),← two_mul]
  rw [show (2*m+2)/2=m+1 by omega,show (2*m+1)/2=m by omega,a,
      Nat.cast_mul,Nat.cast_ofNat,pow_succ _ (2*m+1)]
  field_simp

theorem peak_even (m : ℕ) : (2*(m:ℝ)+1) * peak (2*m)^2 ≤ 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [show 2*(m+1)=2*m+2 by omega,peak_same,Nat.cast_succ]
    have e := congrArg (fun u : ℝ => u^2) (peak_step m)
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2*(m:ℝ)+2)^2)
    have h := mul_le_mul_of_nonneg_left ih
      (by positivity : 0 ≤ (2*(m:ℝ)+3)*(2*m+1))
    have v := congrArg (fun y : ℝ => (2*(m:ℝ)+3)*y) e
    linarith

theorem peak_square (k : ℕ) : ((k:ℝ)+1) * peak k ^ 2 ≤ 1 := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, k=2*m ∨ k=2*m+1 := ⟨k/2, by omega⟩
  rcases hm with rfl | rfl
  · push_cast
    exact peak_even m
  · have h := peak_even (m+1)
    rw [show 2*(m+1)=2*m+2 by omega,peak_same,Nat.cast_succ] at h
    push_cast
    linarith [sq_nonneg (peak (2*m+1))]

theorem peak_gap (k : ℕ) :
    peak k ≤ 2*((k:ℝ)+1)*(peak k - peak (k+2)) := by
  obtain ⟨m,hm⟩ : ∃ m : ℕ, k=2*m ∨ k=2*m+1 := ⟨k/2, by omega⟩
  rcases hm with rfl | rfl
  · rw [peak_same]
    push_cast
    have d := sub_nonneg.mpr (show peak (2*m+1) ≤ peak (2*m) by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(m:ℝ)+2)
      linarith [peak_step m,peak_nonneg (2*m)])
    linarith [peak_step m, mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) d]
  · have h := peak_step (m+1)
    rw [show 2*(m+1)+1=2*m+1+2 by omega,show 2*(m+1)=2*m+2 by omega,peak_same,Nat.cast_succ] at h
    push_cast
    have d := sub_nonneg.mpr (show peak (2*m+1+2) ≤ peak (2*m+1) by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 2*(m:ℝ)+4)
      linarith [peak_nonneg (2*m+1)])
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) d]

theorem peak_cube (k : ℕ) : peak k ^ 3 ≤ 2 * (peak k - peak (k+2)) := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (k:ℝ)+1)
  linarith [mul_le_mul_of_nonneg_left (peak_square k) (peak_nonneg k),peak_gap k]

/-- Expected value of F at the number of successes in n independent trials. -/
def trials (η : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | n+1, f => trials η n (fun k => (1-η)*f k + η*f (k+1))

theorem trials_nonneg (η : ℝ) (hp : 0 ≤ η) (hq : η ≤ 1) (n : ℕ)
    (f : ℕ → ℝ) (hf : ∀ k, 0 ≤ f k) : 0 ≤ trials η n f := by
  induction n generalizing f with
  | zero => exact hf 0
  | succ n ih =>
    rw [trials]
    exact ih _ (fun k => add_nonneg (mul_nonneg (sub_nonneg.mpr hq) (hf k))
      (mul_nonneg hp (hf (k+1))))

theorem trials_step (η : ℝ) (hp : 0 ≤ η) (hq : η ≤ 1) (n : ℕ)
    (f g h : ℕ → ℝ) (hf : ∀ k, η * f k + g k ≤ h k) :
    η * trials η n f + trials η n g ≤ trials η n h := by
  induction n generalizing f g h with
  | zero => exact hf 0
  | succ n ih =>
    simp only [trials]
    apply ih
    intro k
    linarith [mul_le_mul_of_nonneg_left (hf k) (sub_nonneg.mpr hq),
      mul_le_mul_of_nonneg_left (hf (k+1)) hp]

def pot (k : ℕ) := 2 * (peak k + peak (k+1))
def lossSeries (η : ℝ) (n : ℕ) :=
  ∑ l ∈ Finset.range n, trials η l (fun k => peak k ^ 3)

theorem trials_peak (η : ℝ) (hp : 0 ≤ η) (hq : η ≤ 1) (n : ℕ) :
    η * trials η n (fun k => peak k ^ 3) + trials η (n+1) pot ≤ trials η n pot := by
  rw [trials]
  apply trials_step _ hp hq
  intro k
  unfold pot
  linarith [mul_le_mul_of_nonneg_left (peak_cube k) hp]

theorem finite_series (η : ℝ) (hp : 0 ≤ η) (hq : η ≤ 1) (n : ℕ) :
    η * lossSeries η n ≤ 3 := by
  have t : η * lossSeries η n + trials η n pot ≤ 3 := by
    induction n with
    | zero => norm_num [lossSeries,trials,pot]
    | succ n ih =>
      unfold lossSeries at *
      rw [Finset.sum_range_succ]
      linarith [trials_peak η hp hq n]
  have np := trials_nonneg η hp hq n pot (fun k => mul_nonneg (by norm_num)
    (add_nonneg (peak_nonneg k) (peak_nonneg (k+1))))
  linarith

theorem thinning {η ε : ℝ} (he : 0 < η) (hq : η ≤ 1)
    (hp : 0 ≤ ε) (hs : 48*ε ≤ η) (n : ℕ) :
    2 * (8 * ε^2 * lossSeries η n) ≤ ε := by
  apply le_of_mul_le_mul_left _ he
  linarith [mul_le_mul_of_nonneg_left (finite_series η he.le hq n)
    (sq_nonneg ε), mul_le_mul_of_nonneg_left hs hp]

end
end OrbitEntropy

/- Elementary probability operators used for independent increments.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real Finset
noncomputable section

/-- A positive unital linear expectation. We only need finite linear combinations. -/
structure Law (A : Type*) where
  eval : (A → ℝ) → ℝ
  const : ∀ c, eval (fun _ => c) = c
  add : ∀ f g, eval (fun x => f x + g x) = eval f + eval g
  mul : ∀ c f, eval (fun x => c * f x) = c * eval f
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → eval f ≤ eval g

namespace Law
variable {A B : Type*}

def single (x : A) : Law A where
  eval f := f x
  const _ := rfl
  add _ _ := rfl
  mul _ _ := rfl
  mono h := h x

def finite (S : Finset A) (p : A → ℝ) (hp : ∀ x ∈ S, 0 ≤ p x)
    (ht : ∑ x ∈ S, p x = 1) : Law A where
  eval f := ∑ x ∈ S, p x * f x
  const c := by rw [← sum_mul,ht,one_mul]
  add f g := by simp only [mul_add,sum_add_distrib]
  mul c f := by simp only [mul_sum, mul_left_comm c]
  mono h := sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (h x) (hp x hx))

def bind (P : Law A) (Q : A → Law B) : Law B where
  eval f := P.eval (fun a => (Q a).eval f)
  const c := by simp only [Law.const]
  add f g := by simp only [Law.add]
  mul c f := by simp only [Law.mul]
  mono h := P.mono (fun a => (Q a).mono h)

def map (P : Law A) (g : A → B) : Law B := P.bind (fun a => single (g a))

theorem sub (P : Law A) (f g : A → ℝ) :
    P.eval (fun x => f x - g x) = P.eval f - P.eval g := by
  have E : P.eval (fun x => -g x) = -P.eval g := by simpa using P.mul (-1) g
  simp only [sub_eq_add_neg,P.add,E]

theorem sum (P : Law A) (S : Finset B) (f : A → B → ℝ) :
    P.eval (fun x => ∑ y ∈ S, f x y) = ∑ y ∈ S, P.eval (fun x => f x y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [P.const]
  | @insert y S hy ih => simp only [Finset.sum_insert hy,P.add,ih]

theorem lower (P : Law A) (f : A → ℝ) (c : ℝ) (h : ∀ a, c ≤ f a) : c ≤ P.eval f := by
  simpa only [P.const] using P.mono (f:=fun _ => c) (g:=f) h

theorem upper (P : Law A) (f : A → ℝ) (c : ℝ) (h : ∀ a, f a ≤ c) : P.eval f ≤ c := by
  simpa only [P.const] using P.mono (f:=f) (g:=fun _ => c) h

end Law

def bits (k : ℕ) : Law ℕ := Law.finite (range (k+1)) (atom k)
  (fun _ _ => atom_nonneg _ _) (by
    simp only [atom,← Finset.sum_div,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow,
      Nat.cast_ofNat,div_self (by positivity : (2:ℝ)^k ≠ 0)])

theorem bits_zero (f : ℕ → ℝ) : (bits 0).eval f = f 0 := by
  simp [bits,Law.finite,atom]

theorem bits_succ (k : ℕ) (f : ℕ → ℝ) :
    (bits (k+1)).eval f = ((bits k).eval f + (bits k).eval (fun i => f (i+1))) / 2 := by
  have e := Finset.sum_choose_succ_mul (fun i _ => f i) k
  simp only [bits, Law.finite,atom,div_mul_eq_mul_div,← Finset.sum_div]
  rw [e,pow_succ]
  ring

theorem bits_fubini {A : Type*} (P : Law A) (k : ℕ) (f : A → ℕ → ℝ) :
    P.eval (fun x => (bits k).eval (f x)) =
      (bits k).eval (fun j => P.eval (fun x => f x j)) := by
  simp only [bits,Law.finite]
  rw [P.sum]
  simp only [P.mul]

theorem bits_next (k : ℕ) (f : ℕ → ℝ) :
    (bits k).eval (fun x => (bits 1).eval (fun y => f (x+y))) = (bits (k+1)).eval f := by
  rw [bits_fubini,bits_succ k,bits_succ 0,bits_zero,bits_zero]
  simp only [Nat.zero_add,Nat.add_zero]

abbrev Grid := ℕ × ℕ × ℕ
def box (n : ℕ) := (range n) ×ˢ ((range n) ×ˢ range n)
def mass (k : ℕ) (v : Grid) := atom k v.1 * atom k v.2.1 * atom k v.2.2
def cube (k : ℕ) : Law Grid :=
  (bits k).bind fun i => (bits k).bind fun j => (bits k).map fun l => (i,j,l)

theorem cube_eval (k : ℕ) (f : Grid → ℝ) :
    (cube k).eval f = ∑ x ∈ box (k+1), mass k x * f x := by
  simp only [cube,Law.bind,Law.map,Law.single,bits,Law.finite,box,mass,Finset.sum_product,
    Finset.mul_sum,mul_assoc]

theorem cube_zero (f : Grid → ℝ) : (cube 0).eval f = f 0 := by
  change (bits 0).eval (fun i => (bits 0).eval fun j => (bits 0).eval fun k => f (i,j,k)) = _
  rw [bits_zero,bits_zero,bits_zero]
  rfl

theorem cube_fubini {A : Type*} (P : Law A) (k : ℕ) (f : A → Grid → ℝ) :
    P.eval (fun x => (cube k).eval (f x)) =
      (cube k).eval (fun j => P.eval (fun x => f x j)) := by
  simp only [cube_eval]
  rw [P.sum]
  simp only [P.mul]

theorem cube_next (k : ℕ) (f : Grid → ℝ) :
    (cube k).eval (fun x => (cube 1).eval (fun y => f (x+y))) = (cube (k+1)).eval f := by
  let b := bits k
  let a := bits 1
  let d := bits (k+1)
  have lastTwo (h : ℕ → ℕ → ℝ) :
      b.eval (fun y => b.eval (fun z =>
        a.eval fun j => a.eval fun l => h (y+j) (z+l))) =
      d.eval (fun v => d.eval fun w => h v w) := by
    rw [← bits_next k (fun v => d.eval fun w => h v w)]
    apply congrArg b.eval
    funext y
    rw [bits_fubini b 1 (fun z j => a.eval fun l => h (y+j) (z+l))]
    apply congrArg a.eval
    funext j
    exact bits_next k (fun w => h (y+j) w)
  change b.eval (fun x => b.eval (fun y => b.eval (fun z => a.eval (fun i =>
    a.eval fun j => a.eval fun l => f (x+i,y+j,z+l))))) =
    (bits (k+1)).eval (fun u => d.eval fun v => d.eval fun w => f (u,v,w))
  rw [← bits_next k (fun u => d.eval fun v => d.eval fun w => f (u,v,w))]
  apply congrArg b.eval
  funext x
  let h := fun y z i => a.eval (fun j => a.eval fun l => f (x+i,y+j,z+l))
  have sw : ∀ y, b.eval (fun z => a.eval (h y z)) =
      a.eval (fun i => b.eval fun z => h y z i) := fun y => bits_fubini b 1 (h y)
  change b.eval (fun y => b.eval (fun z => a.eval (h y z))) = _
  simp only [sw]
  rw [bits_fubini b 1 (fun y i => b.eval fun z => h y z i)]
  apply congrArg a.eval
  funext i
  exact lastTwo (fun v w => f (x+i,v,w))

end
end OrbitEntropy

/- The binomial sum bound for an embedded lattice box.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real Finset
noncomputable section

variable {G : Type*} [AddCommGroup G] [LinearOrder G]

def lattice (v : Grid →+ G) (l : ℕ) := (box l).image v

theorem box_card (l : ℕ) : (box l).card = l^3 := by
  simp [box, pow_succ, mul_assoc]

theorem lattice_card (v : Grid →+ G) (hv : Function.Injective v) (l : ℕ) :
    (lattice v l).card = l^3 := by rw [lattice,Finset.card_image_of_injective _ hv,box_card]

theorem cube_loss (F : Multiset G → ℝ) (h : Diminishing F)
    (v : Grid →+ G) (hv : Function.Injective v) (l k : ℕ) (hk : k ≤ l)
    (x : G) (A : Multiset G) :
    (cube k).eval (fun y => diff F (lattice v l) (x + v y) A) ≤
      (peak k)^3 * (8 * ((lattice v l).card : ℝ)) * log 2 := by
  let t (i : Grid) := x + v i
  have ti : Function.Injective t := (add_right_injective x).comp hv
  let W := (box (k+1)).image t
  let T := (box (2*l)).image t
  have size : (T.card : ℝ) = 8 * ((lattice v l).card : ℝ) := by
    dsimp only [T]
    rw [Finset.card_image_of_injective _ ti,box_card,lattice_card v hv]
    push_cast
    ring
  have cover : ∀ u ∈ lattice v l, ∀ z ∈ W, u+z ∈ T := by
    intro u hu z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    apply Finset.mem_image.mpr
    refine ⟨i+j,?_,?_⟩
    · simp only [box,mem_product,mem_range,Prod.fst_add,Prod.snd_add] at hi hj ⊢
      omega
    · simp only [t,map_add,add_left_comm]
  let p := fun z => mass k (Function.invFun t z)
  have ep (i : Grid) : p (t i) = mass k i := by
    simp only [p,Function.leftInverse_invFun ti i]
  have bound : ∀ z ∈ W, p z ≤ peak k ^ 3 := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    rw [ep]
    exact cube_bound _ _ _ _
  have g := weighted_loss F h (lattice v l) W T cover A p (peak k ^ 3)
    (pow_nonneg (peak_nonneg k) _) bound
  unfold W at g
  rw [size,Finset.sum_image ti.injOn] at g
  rw [cube_eval]
  simp only [ep] at g
  exact g

end
end OrbitEntropy

/- IID labelled steps and the expected entropy recursion.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Real Finset
noncomputable section

/-- Each increment has three alternatives. A switch of weight eps records the
    current position and then moves by w. A cube step of weight eta moves by c
    plus three independent fair bits. All remaining increments have law rest. -/
structure Model (G : Type*) [AddCommGroup G] where
  v : Grid →+ G
  inj : Function.Injective v
  w : G
  c : G
  rest : Law G
  eps : ℝ
  eta : ℝ
  ep : 0 < eps
  th : 48 * eps ≤ eta
  prob : eps + eta ≤ 1

namespace Model
variable {G : Type*} [AddCommGroup G] (P : Model G)

theorem eta_pos : 0 < P.eta := by linarith [P.ep,P.th]
theorem rest_pos : 0 ≤ 1-P.eps-P.eta := by linarith [P.prob]

/-- The order of integration is first step outermost. -/
def more (Q : Law (Multiset G)) : Law (Multiset G) where
  eval f := P.eps * Q.eval (fun A => f (0 ::ₘ shift P.w A)) +
    P.eta * (cube 1).eval (fun y => Q.eval (fun A => f (shift (P.c + P.v y) A))) +
    (1-P.eps-P.eta) * P.rest.eval (fun y => Q.eval (fun A => f (shift y A)))
  const a := by simp only [Law.const]; ring
  add f g := by simp only [Law.add]; ring
  mul a f := by simp only [Law.mul]; ring
  mono h := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Q.mono (fun _ => h _)) P.ep.le)
    (mul_le_mul_of_nonneg_left ((cube 1).mono (fun _ => Q.mono (fun _ => h _))) P.eta_pos.le))
    (mul_le_mul_of_nonneg_left (P.rest.mono (fun _ => Q.mono (fun _ => h _))) P.rest_pos)

def history : ℕ → Law (Multiset G)
  | 0 => Law.single 0
  | n+1 => P.more (history n)

theorem next_eval (n : ℕ) (f : Multiset G → ℝ) :
    (P.history (n+1)).eval f =
    P.eps * (P.history n).eval (fun A => f (0 ::ₘ shift P.w A)) +
    P.eta * (cube 1).eval (fun y => (P.history n).eval (fun A => f (shift (P.c + P.v y) A))) +
    (1-P.eps-P.eta) * P.rest.eval (fun y => (P.history n).eval (fun A => f (shift y A))) := rfl

theorem info_next (F : Multiset G → ℝ) (h : Diminishing F) (n : ℕ) :
    (P.history (n+1)).eval F = (P.history n).eval F +
      P.eps * (P.history n).eval (fun A => gain F 0 (shift P.w A)) := by
  rw [P.next_eval]
  simp only [gain,h.invariant,Law.const,Law.sub]
  ring

variable [LinearOrder G]

def spread (F : Multiset G → ℝ) (B : Finset G) (k : ℕ) (x : G) (A : Multiset G) :=
  (cube k).eval (fun y => score F B (shift (x+P.v y) A))

theorem spread_zero (F : Multiset G → ℝ) (B : Finset G) (x : G) (A : Multiset G) :
    P.spread F B 0 x A = score F B (shift x A) := by
  rw [spread,cube_zero,map_zero,add_zero]

theorem spread_switch (F : Multiset G → ℝ) (B : Finset G) (k : ℕ)
    (x : G) (A : Multiset G) :
    P.spread F B k x (0 ::ₘ shift P.w A) =
      P.spread F B k (x+P.w) A -
        (cube k).eval (fun y => diff F B (x+P.v y) (shift P.w A)) := by
  rw [spread,spread, ← Law.sub]
  apply congrArg (cube k).eval
  funext y
  have e : shift (x+P.v y) (0 ::ₘ shift P.w A) =
      (x+P.v y) ::ₘ shift (x+P.v y) (shift P.w A) := by simp [shift]
  rw [e,diff,composite_shift,add_right_comm x (P.v y) P.w]
  ring

theorem spread_cube (F : Multiset G → ℝ) (B : Finset G) (k : ℕ)
    (x : G) (A : Multiset G) :
    (cube 1).eval (fun z => P.spread F B k x (shift (P.c+P.v z) A)) =
      P.spread F B (k+1) (x+P.c) A := by
  unfold spread
  rw [cube_fubini, ← cube_next]
  apply congrArg (cube k).eval
  funext y
  apply congrArg (cube 1).eval
  funext z
  rw [composite_shift,map_add,add_add_add_comm]

theorem spread_rest (F : Multiset G → ℝ) (B : Finset G) (k : ℕ)
    (x : G) (A : Multiset G) (z : G) :
    P.spread F B k x (shift z A) = P.spread F B k (x+z) A := by
  unfold spread
  apply congrArg (cube k).eval
  funext y
  rw [composite_shift,add_right_comm]


def floorGain (M : ℝ) (k : ℕ) : ℝ := M * (1 - 8 * P.eps / P.eta * pot k)

omit [LinearOrder G] in
theorem floor_le (M : ℝ) (hm : 0 ≤ M) (k : ℕ) : P.floorGain M k ≤ M := by
  have ep := P.ep
  have pos := P.eta_pos
  have t : 0 ≤ pot k := mul_nonneg (by norm_num)
    (add_nonneg (peak_nonneg k) (peak_nonneg (k+1)))
  apply le_trans (b := M * 1)
  · apply mul_le_mul_of_nonneg_left _ hm
    exact sub_le_self _ (by positivity)
  simp

omit [LinearOrder G] in
theorem floor_half (M : ℝ) (hm : 0 ≤ M) : M/2 ≤ P.floorGain M 0 := by
  have he := P.eta_pos
  rw [floorGain]
  norm_num [pot]
  apply le_of_mul_le_mul_left _ he
  field_simp
  linarith [mul_le_mul_of_nonneg_left P.th hm]

omit [LinearOrder G] in
theorem floor_step (M : ℝ) (hm : 0 ≤ M) (k : ℕ) :
    P.floorGain M k ≤
      P.eps * (P.floorGain M k - 8*M*peak k ^ 3) +
      P.eta * P.floorGain M (k+1) +
      (1-P.eps-P.eta) * P.floorGain M k := by
  have ee : P.eta * (P.floorGain M (k+1)-P.floorGain M k) =
      8 * M * P.eps * (pot k-pot (k+1)) := by
    have he := P.eta_pos
    unfold floorGain
    field_simp
    ring
  have t : peak k ^ 3 ≤ pot k-pot (k+1) := by
    unfold pot
    linarith [peak_cube k]
  have u := mul_le_mul_of_nonneg_left t (mul_nonneg hm P.ep.le)
  linarith

theorem spread_bound (F : Multiset G → ℝ) (h : Diminishing F)
    (l : ℕ) (hb : F (lattice P.v l).val = (lattice P.v l).card * log 2)
    (n k : ℕ) (hn : n+k ≤ l) (x : G) :
    P.floorGain ((lattice P.v l).card * log 2) k ≤
      (P.history n).eval (P.spread F (lattice P.v l) k x) := by
  let B := lattice P.v l
  let M := (B.card : ℝ) * log 2
  have hm : 0 ≤ M := mul_nonneg (by positivity) (log_nonneg (by norm_num))
  induction n generalizing k x with
  | zero =>
    change P.floorGain M k ≤ P.spread F B k x 0
    have hb' : F B.val = M := hb
    simp only [spread,shift,Multiset.map_zero,score_empty F h,hb',Law.const]
    exact P.floor_le M hm k
  | succ n ih =>
    have i (z : G) : P.floorGain M k ≤ (P.history n).eval (P.spread F B k z) :=
      ih k (by omega) z
    have j := ih (k+1) (by omega) (x+P.c)
    have s : P.floorGain M k - 8*M*peak k ^ 3 ≤ (P.history n).eval
        (fun A => P.spread F B k x (0 ::ₘ shift P.w A)) := by
      simp only [spread_switch,Law.sub]
      apply sub_le_sub (i (x+P.w))
      apply Law.upper
      intro A
      have g := cube_loss F h P.v P.inj l k (by omega) x (shift P.w A)
      dsimp only [M,B]
      linarith
    have c : P.floorGain M (k+1) ≤ (cube 1).eval
        (fun z => (P.history n).eval (fun A => P.spread F B k x (shift (P.c+P.v z) A))) := by
      rw [← cube_fubini (P.history n) 1
        (fun A z => P.spread F B k x (shift (P.c+P.v z) A))]
      simp only [spread_cube]
      exact j
    have r : P.floorGain M k ≤ P.rest.eval
        (fun z => (P.history n).eval (fun A => P.spread F B k x (shift z A))) := by
      apply Law.lower
      intro z
      simp only [spread_rest]
      exact i (x+z)
    rw [P.next_eval]
    exact le_trans (P.floor_step M hm k)
       (add_le_add (add_le_add (mul_le_mul_of_nonneg_left s P.ep.le)
          (mul_le_mul_of_nonneg_left c P.eta_pos.le)) (mul_le_mul_of_nonneg_left r P.rest_pos))

theorem process_bound (F : Multiset G → ℝ) (h : Diminishing F)
    (l : ℕ) (hl : 0 < l)
    (hb : F (lattice P.v l).val = (lattice P.v l).card * log 2)
    (n : ℕ) (hn : n ≤ l) :
    n * P.eps * (log 2 / 2) ≤ (P.history n).eval F := by
  let B := lattice P.v l
  have hp : (0 : ℝ) < B.card := by
    dsimp only [B]
    rw [lattice_card _ P.inj]
    positivity
  induction n with
  | zero =>
    change (↑(0:ℕ) : ℝ) * P.eps * (log 2 / 2) ≤ F 0
    simp [h.empty]
  | succ n ih =>
    have i := ih (by omega)
    have m : 0 ≤ (B.card : ℝ)*log 2 := mul_nonneg hp.le (log_nonneg (by norm_num))
    have low := le_trans (P.floor_half _ m) (P.spread_bound F h l hb n 0 (by omega) P.w)
    have e : (log 2 / 2) ≤ (P.history n).eval (fun A => gain F 0 (shift P.w A)) := by
      apply le_of_mul_le_mul_left _ hp
      rw [← Law.mul]
      rw [← mul_div_assoc]
      apply le_trans low
      apply Law.mono
      intro A
      rw [spread_zero]
      exact score_le F h B _
    rw [info_next _ _ h, Nat.cast_succ]
    linarith [mul_le_mul_of_nonneg_left e P.ep.le]

variable {M : Type*} [DecidableEq M] [AddCommGroup M]

/-- At every horizon n, the expected entropy of the switch sum is at least
    n times half the entropy of one fair bit times the switch probability.
    Unique sums in ONE n-box suffice. Non-cube moves and their multiplicities
    are unrestricted. -/
theorem orbit_entropy (f : G → M)
    (ha : ∀ z, ∃ T : M ≃+ M, ∀ u, f (z+u) = T (f u))
    (n : ℕ) (hn : 0 < n) (hd : (values f (lattice P.v n).val).Nodup) :
    n * P.eps * (log 2 / 2) ≤
      (P.history n).eval (fun A => entropy (values f A)) :=
  P.process_bound (info f) (orbit_diminishing f ha) n hn (info_dissociated f _ hd) n le_rfl

end Model

end
end OrbitEntropy

/- From the formal Laurent theorem to the finite random-sum theorem.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Spacing
noncomputable section

def coord3 : Grid →+ Vec 3 where
  toFun x := fun i => if i=0 then x.1 else if i=1 then x.2.1 else (x.2.2:ℤ)
  map_zero' := by ext i; simp
  map_add' x y := by
    ext i
    by_cases h : i = 0
    · simp [h]
    by_cases t : i = 1 <;> simp [h,t]

theorem coord3_inj : Function.Injective coord3 := by
  rintro ⟨x,y,z⟩ ⟨a,b,c⟩ h
  have t := congrFun h 0
  have u := congrFun h 1
  have v := congrFun h 2
  norm_num [coord3] at t u v
  simp [show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide] at v
  exact Prod.ext t (Prod.ext u v)

def digits (S : Multiset (Vec 3)) : Laurent 3 := (S.map Spacing.mono).sum

theorem digits_coeff (S : Multiset (Vec 3)) (u : Vec 3) :
    (digits S).coeff u = (S.count u : ℤ) := by
  induction S using Multiset.induction_on with
  | empty => simp [digits]
  | @cons v S ih =>
    have e : digits (v ::ₘ S) = Spacing.mono v + digits S := by simp [digits]
    rw [e, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,ih,Multiset.count_cons,
      Spacing.mono, AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    by_cases h : u=v
    · simp [h,add_comm]
    simp [h,Ne.symm h]

theorem digit_inj : Function.Injective digits := by
  intro S T h
  apply Multiset.ext.mpr
  intro i
  have e := congrArg (fun P : Laurent 3 => P.coeff i) h
  change (digits S).coeff i = (digits T).coeff i at e
  rw [digits_coeff,digits_coeff] at e
  exact_mod_cast e

theorem digit_flat (S T : Multiset (Vec 3)) (hs : S.Nodup) (ht : T.Nodup) :
    ∀ i, (digits S-digits T).coeff i = -1 ∨ (digits S-digits T).coeff i = 0 ∨
      (digits S-digits T).coeff i = 1 := by
  intro i
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,digits_coeff,digits_coeff]
  have h := Multiset.nodup_iff_count_le_one.mp hs i
  have g := Multiset.nodup_iff_count_le_one.mp ht i
  omega

variable {G M : Type*} [AddCommGroup G] [AddCommGroup M]

def label (P : Model G) (x : G) := coord3 (Function.invFun P.v x)

theorem label_at (P : Model G) (i : Grid) : label P (P.v i) = coord3 i := by
  simp only [label,Function.leftInverse_invFun P.inj i]

variable [LinearOrder G]

theorem label_inj (P : Model G) (n : ℕ) {x y : G} (hx : x ∈ lattice P.v n)
    (hy : y ∈ lattice P.v n) (he : label P x = label P y) : x=y := by
  obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hy
  rw [label_at,label_at] at he
  rw [coord3_inj he]

theorem label_nodup (P : Model G) (n : ℕ) {S : Multiset G}
    (hs : S ≤ (lattice P.v n).val) : (S.map (label P)).Nodup := by
  refine Multiset.Nodup.map_on ?_ (Multiset.nodup_of_le hs (lattice P.v n).nodup)
  intro x hx y hy he
  exact label_inj P n (Multiset.mem_of_le hs hx) (Multiset.mem_of_le hs hy) he

theorem label_restore (P : Model G) (n : ℕ) {S T : Multiset G}
    (hs : S ≤ (lattice P.v n).val) (ht : T ≤ (lattice P.v n).val)
    (eq : S.map (label P) = T.map (label P)) : S=T := by
  apply (Multiset.Nodup.ext (Multiset.nodup_of_le hs (lattice P.v n).nodup)
    (Multiset.nodup_of_le ht (lattice P.v n).nodup)).mpr
  intro x
  constructor
  · intro hx
    have h : label P x ∈ T.map (label P) := eq ▸ Multiset.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp h
    exact (label_inj P n (Multiset.mem_of_le ht hy) (Multiset.mem_of_le hs hx) he) ▸ hy
  · intro hx
    have h : label P x ∈ S.map (label P) := eq.symm ▸ Multiset.mem_map.mpr ⟨x,hx,rfl⟩
    obtain ⟨y,hy,he⟩ := Multiset.mem_map.mp h
    exact (label_inj P n (Multiset.mem_of_le hs hy) (Multiset.mem_of_le ht hx) he) ▸ hy

theorem read_digits (P : Model G) (f : G → M) (E : Laurent 3 →+ M) (N : ℕ)
    (hf : ∀ i, f (P.v i) = E (Spacing.mono (N • coord3 i))) (n : ℕ) {S : Multiset G}
    (hs : S ≤ (lattice P.v n).val) :
    E (dilate N (digits (S.map (label P)))) = (S.map f).sum := by
  induction S using Multiset.induction_on with
  | empty => simp [digits]
  | @cons x S ih =>
    have hx : x ∈ lattice P.v n := Multiset.mem_of_le hs (Multiset.mem_cons_self _ _)
    have h := ih (le_trans (Multiset.le_cons_self _ _) hs)
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.map_cons, label_at,Multiset.map_cons,Multiset.sum_cons,hf,← h]
    have w : digits (coord3 i ::ₘ S.map (label P)) =
        Spacing.mono (coord3 i) + digits (S.map (label P)) := by simp [digits]
    rw [w,map_add,map_add,dilate_mono,mono_pow]

theorem laurent_orbit (p : Laurent 3) (hp : Irreducible p) (hgen : ¬ LGen p) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (P : Model G) (f : G → M) (E : Laurent 3 →+ M),
        (∀ g, E g = 0 → p ∣ g) →
        (∀ i, f (P.v i) = E (Spacing.mono (N • coord3 i))) →
        ∀ n : ℕ, (values f (lattice P.v n).val).Nodup := by
  obtain ⟨N,hN,h⟩ := laurent_main hp hgen
  refine ⟨N,hN,?_⟩
  intro P f E hE hf n
  apply Multiset.Nodup.map_on _ (lattice P.v n).nodup.powerset
  intro S hs T ht eq
  have hS := Multiset.mem_powerset.mp hs
  have hT := Multiset.mem_powerset.mp ht
  have ez : E (dilate N (digits (S.map (label P)) - digits (T.map (label P)))) = 0 := by
    rw [map_sub,map_sub,read_digits P f E N hf n hS,read_digits P f E N hf n hT]
    exact sub_eq_zero.mpr eq
  exact label_restore P n hS hT (digit_inj (sub_eq_zero.mp (by
    by_contra hn
    exact h _ hn (digit_flat _ _ (label_nodup P n hS) (label_nodup P n hT)) (hE _ ez))))

open Real
variable [DecidableEq M]

/-- Joint theorem. The period is independent of the horizon and of the other directions. -/
theorem laurent_process (p : Laurent 3) (hp : Irreducible p) (hgen : ¬ LGen p) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (P : Model G) (f : G → M) (E : Laurent 3 →+ M),
        (∀ g, E g = 0 → p ∣ g) →
        (∀ i, f (P.v i) = E (Spacing.mono (N • coord3 i))) →
        (∀ z, ∃ T : M ≃+ M, ∀ u, f (z+u) = T (f u)) →
        ∀ n : ℕ, 0 < n → n * P.eps * (log 2 / 2) ≤
          (P.history n).eval (fun A => entropy (values f A)) := by
  obtain ⟨N,hN,h⟩ := laurent_orbit (G:=G) (M:=M) p hp hgen
  exact ⟨N,hN,fun P f E hE hf ha n hn =>
    P.orbit_entropy f ha n hn (h P f E hE hf n)⟩

end
end OrbitEntropy

/- A concrete quotient instance. No assumptions on a stochastic tail or pair laws.
   Technical work by ChatGPT/Codex. Project directed by Willy Nilsson. -/
namespace OrbitEntropy
open Spacing Real
noncomputable section

abbrev lamps (p : Laurent 3) := Laurent 3 ⧸ Ideal.span ({p} : Set (Laurent 3))

def project (p : Laurent 3) : Laurent 3 →+* lamps p :=
  Ideal.Quotient.mk (Ideal.span ({p} : Set (Laurent 3)))

def lamp (p : Laurent 3) (z : Vec 3) := project p (Spacing.mono z)

theorem lamp_add (p : Laurent 3) (s t : Vec 3) :
    lamp p (s+t) = lamp p s * lamp p t := by
  rw [lamp,lamp,lamp,← mono_mul,map_mul]

theorem lamp_zero (p : Laurent 3) : lamp p 0 = 1 := by
  have t : Spacing.mono (0 : Vec 3) = 1 := AddMonoidAlgebra.one_def.symm
  rw [lamp,t,map_one]

theorem lamp_translate (p : Laurent 3) (z : Vec 3) :
    ∃ T : lamps p ≃+ lamps p, ∀ u, lamp p (z+u) = T (lamp p u) := by
  let T : lamps p ≃+ lamps p :=
    { toFun := fun x => lamp p z * x
      invFun := fun x => lamp p (-z) * x
      left_inv := fun x => by dsimp only; rw [← mul_assoc,← lamp_add,neg_add_cancel,lamp_zero,one_mul]
      right_inv := fun x => by dsimp only; rw [← mul_assoc,← lamp_add,add_neg_cancel,lamp_zero,one_mul]
      map_add' := fun x y => mul_add _ x y }
  exact ⟨T, fun u => lamp_add p z u⟩

theorem project_zero (p g : Laurent 3) (h : project p g = 0) : p ∣ g :=
  Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h)

def gridStep (N : ℕ) : Grid →+ Vec 3 := (nsmulAddMonoidHom N).comp coord3

theorem gridStep_inj (N : ℕ) (hN : 0 < N) : Function.Injective (gridStep N) := by
  intro i j e
  apply coord3_inj
  funext t
  have a : (N:ℤ)*coord3 i t = (N:ℤ)*coord3 j t := by
    change N • coord3 i = N • coord3 j at e
    simpa [nsmul_eq_mul] using congrFun e t
  exact mul_left_cancel₀ (by exact_mod_cast hN.ne' : (N:ℤ) ≠ 0) a

def sample (N : ℕ) (hN : 0 < N) : Model (Vec 3) where
  v := gridStep N
  inj := gridStep_inj N hN
  w := 0
  c := 0
  rest := Law.single 0
  eps := 1/96
  eta := 1/2
  ep := by norm_num
  th := by norm_num
  prob := by norm_num

open scoped Classical in
theorem quotient_entropy (p : Laurent 3) (hp : Irreducible p) (hgen : ¬ LGen p) :
    ∃ N : ℕ, 0 < N ∧
      ∀ P : Model (Vec 3), P.v = gridStep N →
      ∀ n : ℕ, 0 < n → n * P.eps * (log 2 / 2) ≤
        (P.history n).eval (fun A => entropy (values (lamp p) A)) := by
  let : LinearOrder (Vec 3) := linearOrderOfSTO WellOrderingRel
  obtain ⟨N,hN,h⟩ := laurent_process (G:=Vec 3) (M:=lamps p) p hp hgen
  refine ⟨N,hN,?_⟩
  intro P hv n hn
  apply h P (lamp p) (project p).toAddMonoidHom (project_zero p) _ (lamp_translate p) n hn
  intro i
  rw [hv]
  rfl

open scoped Classical in
/-- Instantiated witness including an explicit positive constant at every horizon. -/
theorem witness (p : Laurent 3) (hp : Irreducible p) (hgen : ¬ LGen p) :
    ∃ N : ℕ, ∃ hN : 0 < N, ∀ n : ℕ, 0 < n →
      (n:ℝ) * log 2 / 192 ≤
        ((sample N hN).history n).eval (fun A => entropy (values (lamp p) A)) := by
  obtain ⟨N,hN,h⟩ := quotient_entropy p hp hgen
  refine ⟨N,hN,?_⟩
  intro n hn
  have t := h (sample N hN) rfl n hn
  change (n:ℝ) * (1/96) * (log 2 / 2) ≤ _ at t
  linarith

end
end OrbitEntropy

