import Mathlib

open scoped BigOperators

/-- A projective measurement as in equation (32), up to column phases and outcome labels. -/
def dephasingFourierMeasurement {d : ℕ}
    (V : Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ (a c : Fin d → ℂ) (relabel : Equiv.Perm (Fin d)),
    (∀ j, Complex.normSq (a j) = 1) ∧
    (∀ x, Complex.normSq (c x) = 1) ∧
    ∀ j x, V.val j x =
      a j * c x / (Real.sqrt (d : ℝ) : ℂ) *
        Complex.exp ((2 * (Real.pi : ℂ) * (j.val : ℂ) *
          ((relabel x).val : ℂ) / (d : ℂ)) * Complex.I)

/-- A pair of coordinate and measurement projectors fails to commute. -/
def dephasingNotFullyCompatible {d : ℕ}
    (V : Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ x j,
    let P : Matrix (Fin d) (Fin d) ℂ := fun k l => V.val k x * star (V.val l x)
    let E : Matrix (Fin d) (Fin d) ℂ := Matrix.single j j 1
    P * E ≠ E * P

/-- One-time law from a diagonal initial system density. -/
noncomputable def dephasingProb1 {d : ℕ}
    (r : Fin d → ℝ) (V : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) : ℝ :=
  ∑ j, r j * Complex.normSq (V.val j x)

/-- Two-time joint Lueders law, expanded using a density operator ensemble. -/
noncomputable def dephasingProb2 {d : ℕ} {B : Type}
    [NormedAddCommGroup B] [InnerProductSpace ℂ B]
    (U : Fin d → ℝ → B →L[ℂ] B) (q : ℕ → ℝ) (b : ℕ → B)
    (r : Fin d → ℝ) (V : Matrix.unitaryGroup (Fin d) ℂ)
    (t₀ : ℝ) (y : Fin d) (t₂ : ℝ) (x : Fin d) (t₁ : ℝ) : ℝ :=
  ∑ j, (r j * Complex.normSq (V.val j x)) *
    (∑' n, q n * ‖∑ k, (star (V.val k y) * V.val k x) •
      U k (t₂ - t₁) (U j (t₁ - t₀) (b n))‖ ^ 2)

/-- The necessity of the phase-modified Fourier measurement family. -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ) (B : Type) [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
    (U : Fin d → ℝ → B →L[ℂ] B) (q : ℕ → ℝ) (b : ℕ → B)
    (r : Fin d → ℝ) (V : Matrix.unitaryGroup (Fin d) ℂ) (t₀ : ℝ),
    0 < d →
    (∀ j z, U j 0 z = z) →
    (∀ j s t z, U j (s + t) z = U j s (U j t z)) →
    (∀ j s z, ‖U j s z‖ = ‖z‖) →
    (∀ j z, Continuous (fun t => U j t z)) →
    (∀ n, 0 ≤ q n) → HasSum q 1 → (∀ n, 0 < q n → ‖b n‖ = 1) →
    (∀ j, 0 ≤ r j) → (∑ j, r j) = 1 → r ≠ (fun _ => 1 / (d : ℝ)) →
    dephasingNotFullyCompatible V →
    (∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
      (∑ x, dephasingProb1 r V x) = 1 ∧
      (∀ y, (∑ x, dephasingProb2 U q b r V t₀ y t₂ x t₁) = dephasingProb1 r V y) ∧
      (∀ x, (∑ y, dephasingProb2 U q b r V t₀ y t₂ x t₁) = dephasingProb1 r V x)) →
    (∃ t₁ t₂ t₁' t₂' : ℝ, t₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₀ ≤ t₁' ∧ t₁' ≤ t₂' ∧
      ∃ x y, dephasingProb2 U q b r V t₀ y t₂ x t₁ ≠
        dephasingProb2 U q b r V t₀ y t₂' x t₁') →
    dephasingFourierMeasurement V
