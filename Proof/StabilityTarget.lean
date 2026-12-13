import OrbitEntropy

open MvPolynomial

namespace StabilityTarget

/-- The expanded conclusion below mentions neither project predicate. -/
theorem ordinary_spacing_expanded : ∀ (k : ℕ) (P : MvPolynomial (Fin k) ℤ), P ≠ 0 → Irreducible P →
    ¬ (Irreducible P ∧ ∃ s t : Fin k →₀ ℕ, s ≠ t ∧ P ∣ monomial s (1 : ℤ) - monomial t 1) →
    ∃ N : ℕ, 0 < N ∧ ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 →
    (∀ s, Q.coeff s = -1 ∨ Q.coeff s = 0 ∨ Q.coeff s = 1) → ¬ P ∣ expand N Q :=
  OMA.S_mo_466903.main

/-- The exponential conclusion, spelling out the coefficients and quantifiers. -/
theorem ordinary_height_expanded {k : ℕ} (P : MvPolynomial (Fin k) ℤ) (hp : Irreducible P)
    (hn : ¬ OMA.S_mo_466903.IsGenCyclotomic P) (hc : ¬ ∃ a : ℤ, P = C a) :
    ∃ (r : ℝ) (B : ℕ), 0 < r ∧ r < 1 ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ Q : MvPolynomial (Fin k) ℤ, Q ≠ 0 → P ∣ expand N Q →
      ∃ s ∈ Q.support, 1 < ‖((Q.coeff s : ℤ):ℂ)‖ * r^N :=
  Spacing.exponential hp hn hc

/-- The Laurent equivalence expanded into the integer group algebra. -/
theorem laurent_spacing_iff_expanded {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : Irreducible p) :
    (∃ n : ℕ, 0 < n ∧ ∀ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 →
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) →
      ¬ p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n) g) ↔
    ¬ (Irreducible p ∧ ∃ s t : Fin k → ℤ, s ≠ t ∧
      p ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1) :=
  Spacing.laurent_iff hp

/-- A single witness works for all positive integers when spacing fails. -/
theorem simultaneous_flat_witness_expanded {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : p ≠ 0) (hn : ¬ Spacing.LSpaced p) :
    ∃ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 ∧
      (∀ s, g.coeff s = -1 ∨ g.coeff s = 0 ∨ g.coeff s = 1) ∧
      ∀ n : ℕ, 0 < n → p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom n) g :=
  (Spacing.simultaneous_witness hp).mp hn


/-- The Laurent height estimate, expanded into the integer group algebra. -/
theorem laurent_height_expanded {k : ℕ} (p : AddMonoidAlgebra ℤ (Fin k → ℤ)) (hp : Irreducible p)
    (hn : ¬ (Irreducible p ∧ ∃ s t : Fin k → ℤ, s ≠ t ∧
      p ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1))
    (hc : ∀ a : ℤ, a ≠ 0 → ¬ p ∣ AddMonoidAlgebra.single (0 : Fin k → ℤ) a) :
    ∃ (c : ℝ) (B : ℕ), 1 < c ∧ 0 < B ∧
      ∀ N : ℕ, B ≤ N → ∀ g : AddMonoidAlgebra ℤ (Fin k → ℤ), g ≠ 0 →
      p ∣ AddMonoidAlgebra.mapDomainRingHom ℤ (nsmulAddMonoidHom N) g →
      ∃ j : Fin k → ℤ, c^N < |(g.coeff j:ℝ)| := by
  apply Spacing.laurent_growth hp hn
  intro a ha
  have he : Spacing.inc (C a : MvPolynomial (Fin k) ℤ) =
      AddMonoidAlgebra.single (0 : Fin k → ℤ) a := by
    change Spacing.inc (monomial 0 a : MvPolynomial (Fin k) ℤ) = _
    rw [Spacing.inc_monomial,map_zero]
  rw [he]
  exact hc a ha

#print axioms OMA.S_mo_466903.main
#print axioms Spacing.exterior
#print axioms Spacing.exponential_of_root
#print axioms Spacing.top_valuation
#print axioms Spacing.exponential
#print axioms Spacing.laurent_main
#print axioms Spacing.laurent_exponential
#print axioms Spacing.laurent_iff
#print axioms Spacing.classification
#print axioms Spacing.laurent_classification
#print axioms Spacing.simultaneous_witness
#print axioms Spacing.inc_irreducible
#print axioms Spacing.spacing_equivalence
#print axioms Spacing.inc_not_gen
#print axioms Spacing.ordinary_iff
#print axioms Spacing.laurent_intrinsic
#print axioms Spacing.ordinary_growth
#print axioms Spacing.laurent_growth

/- Expanded checks for the entropy application. -/
open Real OrbitEntropy
open scoped Classical in
theorem concrete_entropy_expanded (p : AddMonoidAlgebra ℤ (Fin 3 → ℤ)) (hp : Irreducible p)
    (hx : ¬ ∃ s t : Fin 3 → ℤ, s ≠ t ∧
        p ∣ AddMonoidAlgebra.single s 1 - AddMonoidAlgebra.single t 1) :
    ∃ N : ℕ, ∃ hN : 0 < N, ∀ n : ℕ, 0 < n →
      (n:ℝ) * log 2 / 192 ≤
        ((sample N hN).history n).eval (fun A => entropy (values (lamp p) A)) :=
  witness p hp (fun h => hx h.2)

theorem finite_entropy_expanded {D M : Type*} [AddCommGroup D] [LinearOrder D] [DecidableEq M] [AddCommGroup M]
    (P : Model D) (f : D → M)
    (ha : ∀ z, ∃ T : M ≃+ M, ∀ u, f (z+u) = T (f u))
    (n : ℕ) (hn : 0 < n)
    (hd : ((lattice P.v n).val.powerset.map (fun S => (S.map f).sum)).Nodup) :
    n * P.eps * (log 2 / 2) ≤
      (P.history n).eval (fun A => entropy (A.powerset.map (fun S => (S.map f).sum))) :=
  P.orbit_entropy f ha n hn hd
#print axioms OrbitEntropy.info_dissociated
#print axioms OrbitEntropy.info_decrease
#print axioms OrbitEntropy.info_shift
#print axioms OrbitEntropy.sum_debit
#print axioms OrbitEntropy.finite_orbit_loss
#print axioms OrbitEntropy.binary_transfer
#print axioms OrbitEntropy.cube_bound
#print axioms OrbitEntropy.finite_series
#print axioms OrbitEntropy.cube_next
#print axioms OrbitEntropy.cube_loss
#print axioms OrbitEntropy.Model.spread_bound
#print axioms OrbitEntropy.Model.orbit_entropy
#print axioms OrbitEntropy.laurent_process
#print axioms OrbitEntropy.quotient_entropy
#print axioms OrbitEntropy.witness


#print axioms ordinary_spacing_expanded
#print axioms ordinary_height_expanded
#print axioms laurent_spacing_iff_expanded
#print axioms simultaneous_flat_witness_expanded
#print axioms laurent_height_expanded
#print axioms concrete_entropy_expanded
#print axioms finite_entropy_expanded

end StabilityTarget
