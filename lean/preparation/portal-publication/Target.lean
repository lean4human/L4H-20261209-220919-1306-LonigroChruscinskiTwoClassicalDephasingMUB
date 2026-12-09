import Mathlib

open scoped BigOperators ComplexOrder Kronecker Matrix

/-- The coordinate projector onto the j-th dephasing basis vector. -/
noncomputable def dephasingBasisProjector {d : ℕ} (j : Fin d) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single j j 1

/-- The time-homogeneous Hamiltonian on system times bath, as in equation (9). -/
noncomputable def dephasingHamiltonian {d m : ℕ}
    (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  ∑ j, dephasingBasisProjector j ⊗ₖ Hs j

noncomputable def dephasingPropagator {d m : ℕ}
    (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  NormedSpace.exp ((-(t : ℂ) * Complex.I) • dephasingHamiltonian Hs)

/-- The rank-one projector onto column x of the measurement matrix. -/
noncomputable def dephasingMeasurementProjector {d : ℕ}
    (V : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  fun i j => V.val i x * star (V.val j x)

noncomputable def dephasingLuders {d m : ℕ}
    (V : Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d)
    (X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  (dephasingMeasurementProjector V x ⊗ₖ 1) * X * (dephasingMeasurementProjector V x ⊗ₖ 1)

noncomputable def dephasingUnitaryEvolution {d m : ℕ}
    (U X : Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ) :
    Matrix (Fin d × Fin m) (Fin d × Fin m) ℂ :=
  U * X * star U

/-- Equation (2) for a single measurement on the system. -/
noncomputable def dephasingProb1 {d m : ℕ}
    (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ)
    (σ : Matrix (Fin m) (Fin m) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (t₀ : ℝ) (y : Fin d) (t₁ : ℝ) : ℂ :=
  Matrix.trace (dephasingLuders V y
    (dephasingUnitaryEvolution (dephasingPropagator Hs (t₁ - t₀)) (ρ ⊗ₖ σ)))

/-- Equation (2) for two measurements with joint evolution between them. -/
noncomputable def dephasingProb2 {d m : ℕ}
    (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ)
    (σ : Matrix (Fin m) (Fin m) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (t₀ : ℝ)
    (y : Fin d) (t₂ : ℝ) (x : Fin d) (t₁ : ℝ) : ℂ :=
  Matrix.trace (dephasingLuders V y
    (dephasingUnitaryEvolution (dephasingPropagator Hs (t₂ - t₁))
      (dephasingLuders V x
        (dephasingUnitaryEvolution (dephasingPropagator Hs (t₁ - t₀)) (ρ ⊗ₖ σ)))))

def dephasingTwoClassical {d m : ℕ}
    (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ)
    (σ : Matrix (Fin m) (Fin m) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (t₀ : ℝ) : Prop :=
  ∀ t₁ t₂ : ℝ, t₀ ≤ t₁ → t₁ ≤ t₂ →
    (∑ x, dephasingProb1 Hs σ ρ V t₀ x t₁) = 1 ∧
    (∀ y, (∑ x, dephasingProb2 Hs σ ρ V t₀ y t₂ x t₁) = dephasingProb1 Hs σ ρ V t₀ y t₂) ∧
    (∀ x, (∑ y, dephasingProb2 Hs σ ρ V t₀ y t₂ x t₁) = dephasingProb1 Hs σ ρ V t₀ x t₁)

def dephasingTimeDependent {d m : ℕ}
    (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ)
    (σ : Matrix (Fin m) (Fin m) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (t₀ : ℝ) : Prop :=
  ∃ t₁ t₂ t₁' t₂' : ℝ, t₀ ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₀ ≤ t₁' ∧ t₁' ≤ t₂' ∧
    ∃ x y, dephasingProb2 Hs σ ρ V t₀ y t₂ x t₁ ≠ dephasingProb2 Hs σ ρ V t₀ y t₂' x t₁'

def dephasingNotFullyCompatible {d : ℕ} (V : Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ x j, dephasingMeasurementProjector V x * dephasingBasisProjector j ≠
    dephasingBasisProjector j * dephasingMeasurementProjector V x

/-- Mutual unbiasedness as a necessary condition for time-dependent two-classicality. -/
def wishpool_target_prop : Prop :=
  ∀ (d m : ℕ) (Hs : Fin d → Matrix (Fin m) (Fin m) ℂ)
    (σ : Matrix (Fin m) (Fin m) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (V : Matrix.unitaryGroup (Fin d) ℂ) (t₀ : ℝ),
    (∀ j, (Hs j).IsHermitian) → σ.PosSemidef → Matrix.trace σ = 1 →
    ρ.PosSemidef → Matrix.trace ρ = 1 →
    (∀ i j, i ≠ j → ρ i j = 0) → ρ ≠ (1 / (d : ℂ)) • 1 →
    dephasingNotFullyCompatible V → dephasingTwoClassical Hs σ ρ V t₀ →
    dephasingTimeDependent Hs σ ρ V t₀ →
    ∀ j x, Complex.normSq (V.val j x) = 1 / (d : ℝ)
