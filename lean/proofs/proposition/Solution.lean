-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation

-- The block witness and trace calculations adapt work by the trureturing
-- contributors at The Omega Institute (Apache-2.0).
-- https://github.com/the-omega-institute/trureturing/blob/0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5/D5/S3/Quantum/Decoherence/DephasingTwoClassicalityBlockRefutation.lean
-- See lines 100–333 of the upstream file and https://www.apache.org/licenses/LICENSE-2.0.
-- The scalar bath uses the positive-energy sector. The bridge lemmas identify its
-- one- and two-time laws with the trace laws of the equally weighted two-sector bath.
-- A zero entry of the measurement excludes equation (32) of Lonigro and Chruściński.

private noncomputable def l4h1306_blocks : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![0, D5.S3.Quantum.FiniteDimensional.qubitZ, (2 : ℂ) • D5.S3.Quantum.FiniteDimensional.qubitZ]

private noncomputable def l4h1306_measurementRaw : Matrix (Fin 3) (Fin 3) ℂ :=
  !![D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2,
     D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2, 0;
     D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2,
     -D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2, 0;
     0, 0, 1]

private theorem l4h1306_measurementRaw_eq_hadamard :
    l4h1306_measurementRaw =
      D5.S3.Quantum.RandomCircuits.HaarTwoCopyTwirl.Hadamard.hadamard (0 : Fin 3) 1
        D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 := by
  rw [l4h1306_measurementRaw.eq_1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [D5.S3.Quantum.RandomCircuits.HaarTwoCopyTwirl.Hadamard.hadamard,
      Matrix.single_apply, Matrix.one_apply]

private theorem l4h1306_amplitude_star :
    star D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 =
      D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 := by
  unfold D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2
  simp

private theorem l4h1306_amplitude_sq :
    D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 ^ 2 = (1 / 2 : ℂ) := by
  have h := D5.S3.Observer.Existence.EmpiricalReflexiveSeparation.complex_sqrt_two_sq
  unfold D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2
  rw [Complex.ofReal_div, Complex.ofReal_ofNat, div_pow, h]
  norm_num

private theorem l4h1306_measurement_unitary :
    l4h1306_measurementRaw ∈ Matrix.unitaryGroup (Fin 3) ℂ := by
  rw [l4h1306_measurementRaw_eq_hadamard]
  apply D5.S3.Quantum.RandomCircuits.HaarTwoCopyTwirl.Hadamard.hadamard_unitary (0 : Fin 3) 1 (by decide)
    D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 l4h1306_amplitude_star
  linear_combination 2 * l4h1306_amplitude_sq

private noncomputable def l4h1306_measurement : Matrix.unitaryGroup (Fin 3) ℂ :=
  ⟨l4h1306_measurementRaw, l4h1306_measurement_unitary⟩

private noncomputable def l4h1306_projectors (x : Fin 3) : Matrix (Fin 3) (Fin 3) ℂ :=
  ![!![1/2, 1/2, 0; 1/2, 1/2, 0; 0, 0, 0],
    !![1/2, -1/2, 0; -1/2, 1/2, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 0, 1]] x

private theorem l4h1306_projector_formula (x : Fin 3) :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector
      l4h1306_measurement x = l4h1306_projectors x := by
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector
  ext i j
  change l4h1306_measurementRaw i x * star (l4h1306_measurementRaw j x) = l4h1306_projectors x i j
  unfold l4h1306_measurementRaw l4h1306_projectors
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [l4h1306_amplitude_star, star_neg] <;>
    linear_combination l4h1306_amplitude_sq

private noncomputable def l4h1306_energies (k : Fin 3 × Fin 2) : ℂ := (k.1 : ℂ) * ![1, -1] k.2

private theorem l4h1306_hamiltonian_diagonal :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.hamiltonian l4h1306_blocks =
      Matrix.diagonal l4h1306_energies := by
  ext ⟨i, b⟩ ⟨j, c⟩
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.hamiltonian
    D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics.basisProjector l4h1306_blocks l4h1306_energies
  fin_cases i <;> fin_cases b <;> fin_cases j <;> fin_cases c <;>
    norm_num [D5.S3.Quantum.FiniteDimensional.qubitZ, Fin.sum_univ_succ, Matrix.sum_apply,
      Matrix.kronecker_apply, Matrix.single_apply, Matrix.diagonal_apply]

private theorem l4h1306_propagator_diagonal (t : ℝ) :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.propagator l4h1306_blocks t =
      Matrix.diagonal (fun k => Complex.exp (-(t : ℂ) * Complex.I * l4h1306_energies k)) := by
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.propagator
  rw [l4h1306_hamiltonian_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal]
  congr 1
  ext k
  simp only [Pi.coe_exp, Pi.smul_apply, smul_eq_mul, ← Complex.exp_eq_exp_ℂ]

private theorem l4h1306_evolution_entries (t : ℝ)
    (X : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) (i j : Fin 3 × Fin 2) :
    D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics.unitaryEvolution
      (D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.propagator l4h1306_blocks t) X i j =
      Complex.exp (-(t : ℂ) * Complex.I * (l4h1306_energies i - l4h1306_energies j)) * X i j := by
  have hj : star (l4h1306_energies j) = l4h1306_energies j := by
    rcases j with ⟨j, b⟩
    unfold l4h1306_energies
    fin_cases j <;> fin_cases b <;> norm_num
  unfold D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics.unitaryEvolution
  rw [l4h1306_propagator_diagonal, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Pi.star_apply]
  have hc : star (Complex.exp (-(t : ℂ) * Complex.I * l4h1306_energies j)) =
      Complex.exp ((t : ℂ) * Complex.I * l4h1306_energies j) := by
    change (starRingEnd ℂ) (Complex.exp (-(t : ℂ) * Complex.I * l4h1306_energies j)) = _
    rw [← Complex.exp_conj]
    congr 1
    have hj' : (starRingEnd ℂ) (l4h1306_energies j) = l4h1306_energies j := hj
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, hj']
    ring
  rw [hc]
  calc
    _ = (Complex.exp (-(t : ℂ) * Complex.I * l4h1306_energies i) *
        Complex.exp ((t : ℂ) * Complex.I * l4h1306_energies j)) * X i j := by ring
    _ = _ := by
      rw [← Complex.exp_add]
      congr 2
      ring

private theorem l4h1306_initial_stationary (t : ℝ) :
    D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics.unitaryEvolution
      (D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.propagator l4h1306_blocks t)
      (Matrix.kroneckerMap (· * ·)
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma) =
      Matrix.kroneckerMap (· * ·)
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma := by
  ext ⟨i, b⟩ ⟨j, c⟩
  rw [l4h1306_evolution_entries]
  unfold D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
  fin_cases i <;> fin_cases b <;> fin_cases j <;> fin_cases c <;>
    norm_num [Matrix.kronecker_apply, Matrix.diagonal_apply]

private theorem l4h1306_post_measurement (x : Fin 3) :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.luders l4h1306_measurement x
      (Matrix.kroneckerMap (· * ·)
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma) =
      ![(5/12 : ℂ), 5/12, 1/6] x • (Matrix.kroneckerMap (· * ·) (l4h1306_projectors x)
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma) := by
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.luders
  rw [l4h1306_projector_formula, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    one_mul, mul_one, ← Matrix.smul_kronecker]
  congr 1
  ext i j
  change Finset.sum Finset.univ (fun k : Fin 3 =>
    Finset.sum Finset.univ (fun l : Fin 3 =>
      l4h1306_projectors x i l * D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l k) *
        l4h1306_projectors x k j) = ![(5/12 : ℂ), 5/12, 1/6] x * l4h1306_projectors x i j
  unfold l4h1306_projectors D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0
  fin_cases x <;> fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, Matrix.diagonal_apply]

private theorem l4h1306_one_time (t : ℝ) (y : Fin 3) :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.prob1 l4h1306_blocks
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l4h1306_measurement 0 y t =
      ![(5/12 : ℂ), 5/12, 1/6] y := by
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.prob1
  rw [l4h1306_initial_stationary, l4h1306_post_measurement, Matrix.trace_smul, Matrix.trace_kronecker]
  unfold Matrix.trace l4h1306_projectors D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
  fin_cases y <;> norm_num [Fin.sum_univ_succ]

private noncomputable def l4h1306_jointLaw (u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := 5 * (2 + Complex.exp (Complex.I * (u : ℂ)) +
    Complex.exp (-(Complex.I * (u : ℂ)))) / 48
  let b := 5 * (2 - Complex.exp (Complex.I * (u : ℂ)) -
    Complex.exp (-(Complex.I * (u : ℂ)))) / 48
  !![a, b, 0; b, a, 0; 0, 0, 1/6]

private theorem l4h1306_luders_trace (y : Fin 3)
    (X : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℂ) :
    Matrix.trace (D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.luders l4h1306_measurement y X) =
      Matrix.trace ((Matrix.kroneckerMap (· * ·) (l4h1306_projectors y) (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X) := by
  have hv : dotProduct (star (fun i => l4h1306_measurement.val i y))
      (fun i => l4h1306_measurement.val i y) = 1 := by
    have hh := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℂ => A y y)
      (Matrix.UnitaryGroup.star_mul_self l4h1306_measurement)
    unfold dotProduct
    simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq, Pi.star_apply] using hh
  have hp := (D5.S3.Quantum.PureState.PureStateHandshake.pure_state_handshake (fun i => l4h1306_measurement.val i y) hv 0).1
  change
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector l4h1306_measurement y *
      D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector l4h1306_measurement y =
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector l4h1306_measurement y at hp
  rw [l4h1306_projector_formula] at hp
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.luders
  rw [l4h1306_projector_formula, Matrix.trace_mul_cycle, ← Matrix.mul_kronecker_mul, hp, one_mul]

private theorem l4h1306_two_time (t₁ t₂ : ℝ) (x y : Fin 3) :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.prob2 l4h1306_blocks
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l4h1306_measurement 0 y t₂ x t₁ =
      l4h1306_jointLaw (t₂ - t₁) y x := by
  unfold D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.prob2
  rw [l4h1306_initial_stationary, l4h1306_post_measurement, l4h1306_luders_trace]
  have he : D5.S3.Quantum.Decoherence.ProjectedUnistochasticDynamics.unitaryEvolution
      (D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.propagator l4h1306_blocks (t₂ - t₁))
      (![(5/12 : ℂ), 5/12, 1/6] x • (Matrix.kroneckerMap (· * ·) (l4h1306_projectors x)
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma)) =
      fun i j => Complex.exp (-((t₂ - t₁ : ℝ) : ℂ) * Complex.I * (l4h1306_energies i - l4h1306_energies j)) *
        (![(5/12 : ℂ), 5/12, 1/6] x • (Matrix.kroneckerMap (· * ·) (l4h1306_projectors x)
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma)) i j := by
    ext i j
    exact l4h1306_evolution_entries _ _ i j
  rw [he]
  change Finset.sum Finset.univ (fun i : Fin 3 × Fin 2 =>
    Finset.sum Finset.univ (fun j : Fin 3 × Fin 2 =>
      (l4h1306_projectors y i.1 j.1 * (1 : Matrix (Fin 2) (Fin 2) ℂ) i.2 j.2) *
        (Complex.exp (-((t₂ - t₁ : ℝ) : ℂ) * Complex.I *
          (l4h1306_energies j - l4h1306_energies i)) *
          (![(5/12 : ℂ), 5/12, 1/6] x * (l4h1306_projectors x j.1 i.1 *
            D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma j.2 i.2))))) = _
  unfold l4h1306_energies l4h1306_projectors D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma l4h1306_jointLaw
  fin_cases x <;> fin_cases y <;>
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_succ, Matrix.kroneckerMap_apply,
      neg_mul, mul_comm ((t₂ - t₁ : ℝ) : ℂ) Complex.I] <;> ring

private theorem l4h1306_consistency :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.twoClassical l4h1306_blocks
      D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
      D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l4h1306_measurement 0 := by
  intro t₁ t₂ _ _
  refine ⟨?_, ?_, ?_⟩
  · simp only [l4h1306_one_time]
    norm_num [Fin.sum_univ_succ]
  · intro y
    simp only [l4h1306_two_time, l4h1306_one_time]
    unfold l4h1306_jointLaw
    fin_cases y <;> norm_num [Fin.sum_univ_succ] <;> ring
  · intro x
    simp only [l4h1306_two_time, l4h1306_one_time]
    unfold l4h1306_jointLaw
    fin_cases x <;> norm_num [Fin.sum_univ_succ] <;> ring

private theorem l4h1306_dependence :
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.timeDependent l4h1306_blocks
      D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
      D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l4h1306_measurement 0 := by
  refine ⟨0, 0, 0, Real.pi, le_refl _, le_refl _, le_refl _, Real.pi_pos.le, 0, 0, ?_⟩
  rw [l4h1306_two_time, l4h1306_two_time]
  unfold l4h1306_jointLaw
  norm_num [Complex.exp_neg, mul_comm Complex.I (Real.pi : ℂ),
    Complex.exp_pi_mul_I]

-- The scalar realization and its comparison with the trace laws.
private noncomputable def l4h1306_weights : Fin 3 → ℝ := ![1/2, 1/3, 1/6]

private noncomputable def l4h1306_bathWeights (n : ℕ) : ℝ := if n = 0 then 1 else 0

private noncomputable def l4h1306_bathVectors (_ : ℕ) : ℂ := 1

private theorem l4h1306_bathWeights_sum : HasSum l4h1306_bathWeights 1 := by
  classical
  have hs : Summable l4h1306_bathWeights := by
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn' : n ≠ 0 := by simpa using hn
    simp [l4h1306_bathWeights, hn']
  convert hs.hasSum using 1
  rw [tsum_eq_single 0]
  · simp [l4h1306_bathWeights]
  · intro n hn
    simp [l4h1306_bathWeights, hn]

private noncomputable def l4h1306_phase (j : Fin 3) (t : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (t : ℂ) * (j.val : ℂ)))

private noncomputable def l4h1306_evolution (j : Fin 3) (t : ℝ) :
    ContinuousLinearMap (RingHom.id ℂ) ℂ ℂ :=
  l4h1306_phase j t • ContinuousLinearMap.id ℂ ℂ

private theorem l4h1306_evolution_apply (j : Fin 3) (t : ℝ) (z : ℂ) :
    l4h1306_evolution j t z = l4h1306_phase j t * z := by
  simp [l4h1306_evolution, smul_eq_mul]

private theorem l4h1306_phase_norm (j : Fin 3) (t : ℝ) : ‖l4h1306_phase j t‖ = 1 := by
  rw [l4h1306_phase, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

private theorem l4h1306_evolution_zero (j : Fin 3) (z : ℂ) : l4h1306_evolution j 0 z = z := by
  simp [l4h1306_evolution_apply, l4h1306_phase]

private theorem l4h1306_evolution_add (j : Fin 3) (s t : ℝ) (z : ℂ) :
    l4h1306_evolution j (s + t) z = l4h1306_evolution j s (l4h1306_evolution j t z) := by
  have hphase : l4h1306_phase j (s + t) = l4h1306_phase j s * l4h1306_phase j t := by
    unfold l4h1306_phase
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp only [l4h1306_evolution_apply, hphase, mul_assoc]

private theorem l4h1306_evolution_norm (j : Fin 3) (t : ℝ) (z : ℂ) :
    ‖l4h1306_evolution j t z‖ = ‖z‖ := by
  simp [l4h1306_evolution_apply, l4h1306_phase_norm]

private theorem l4h1306_evolution_continuous (j : Fin 3) (z : ℂ) :
    Continuous (fun t => l4h1306_evolution j t z) := by
  simp only [l4h1306_evolution_apply, l4h1306_phase]
  fun_prop

private theorem l4h1306_measurement_entries (j x : Fin 3) :
    l4h1306_measurement.val j x = (!![D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2,
     D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2, 0;
     D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2,
     -D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2, 0;
     0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) j x := rfl

private theorem l4h1306_amplitude_mul_self :
    D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 *
      D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 = (1 / 2 : ℂ) := by
  rw [← pow_two, l4h1306_amplitude_sq]

private theorem l4h1306_amplitudeNorm :
    Complex.normSq D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 = (1 / 2 : ℝ) := by
  have h : (Complex.normSq D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 : ℂ) = (1 / 2 : ℂ) := calc
    _ = D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 *
        star D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 :=
      (Complex.mul_conj D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2).symm
    _ = _ := by rw [l4h1306_amplitude_star, l4h1306_amplitude_mul_self]
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using h

private theorem l4h1306_probability1 (x : Fin 3) :
    dephasingProb1 l4h1306_weights l4h1306_measurement x = ![(5/12 : ℝ), 5/12, 1/6] x := by
  fin_cases x <;>
    norm_num [dephasingProb1, l4h1306_weights, Fin.sum_univ_succ,
      l4h1306_measurement_entries, l4h1306_amplitudeNorm]

private theorem l4h1306_probability1_bridge (t : ℝ) (x : Fin 3) :
    (dephasingProb1 l4h1306_weights l4h1306_measurement x : ℂ) =
      D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.prob1 l4h1306_blocks
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l4h1306_measurement 0 x t := by
  rw [l4h1306_probability1, l4h1306_one_time]
  fin_cases x <;> norm_num [Complex.ofReal_div]

private noncomputable def l4h1306_amplitude (x y : Fin 3) (u : ℝ) : ℂ :=
  Finset.sum Finset.univ (fun k =>
    (star (l4h1306_measurement.val k y) * l4h1306_measurement.val k x) * l4h1306_phase k u)

private theorem l4h1306_probability2_scalar (t₁ t₂ : ℝ) (x y : Fin 3) :
    dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
        l4h1306_weights l4h1306_measurement 0 y t₂ x t₁ =
      dephasingProb1 l4h1306_weights l4h1306_measurement x *
        Complex.normSq (l4h1306_amplitude x y (t₂ - t₁)) := by
  unfold dephasingProb2 dephasingProb1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  rw [tsum_eq_single 0]
  · have hfactor :
        Finset.sum Finset.univ (fun k =>
          (star (l4h1306_measurement.val k y) * l4h1306_measurement.val k x) •
          l4h1306_evolution k (t₂ - t₁) (l4h1306_evolution j (t₁ - 0) (l4h1306_bathVectors 0))) =
          l4h1306_amplitude x y (t₂ - t₁) * l4h1306_phase j t₁ := by
      simp only [l4h1306_amplitude, Finset.sum_mul, l4h1306_evolution_apply,
        l4h1306_bathVectors, sub_zero, mul_one, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    rw [hfactor, norm_mul, l4h1306_phase_norm, mul_one]
    simp [l4h1306_bathWeights, Complex.normSq_eq_norm_sq]
  · intro n hn
    simp [l4h1306_bathWeights, hn]

private noncomputable def l4h1306_scalarAmplitudes (u : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let z := Complex.exp (-(Complex.I * (u : ℂ)))
  !![(1 + z) / 2, (1 - z) / 2, 0;
     (1 - z) / 2, (1 + z) / 2, 0;
     0, 0, l4h1306_phase 2 u]

private theorem l4h1306_amplitude_formula (t : ℝ) (x y : Fin 3) :
    l4h1306_amplitude x y t = l4h1306_scalarAmplitudes t y x := by
  have hconj :
      (starRingEnd ℂ) D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 =
        D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence.s2 :=
    l4h1306_amplitude_star
  fin_cases x <;> fin_cases y <;>
    norm_num [l4h1306_amplitude, l4h1306_scalarAmplitudes, Fin.sum_univ_succ,
      l4h1306_measurement_entries, l4h1306_amplitude_star, hconj, star_neg, map_neg,
      neg_mul, mul_neg, l4h1306_amplitude_mul_self, l4h1306_phase] <;> ring

private theorem l4h1306_interference (t : ℝ) (s : ℂ)
    (hreal : (starRingEnd ℂ) s = s) (hsq : s * s = 1) :
    (Complex.normSq ((1 + s * Complex.exp (-(Complex.I * (t : ℂ)))) / 2) : ℂ) =
      (2 + s * Complex.exp (Complex.I * (t : ℂ)) +
        s * Complex.exp (-(Complex.I * (t : ℂ)))) / 4 := by
  let z := Complex.exp (-(Complex.I * (t : ℂ)))
  let w := Complex.exp (Complex.I * (t : ℂ))
  have hconj : (starRingEnd ℂ) z = w := by
    dsimp [z, w]
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal] <;> ring
  have hzw : z * w = 1 := by
    dsimp [z, w]
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hquot : (starRingEnd ℂ) ((1 + s * z) / 2) = (1 + s * w) / 2 := by
    calc
      _ = (starRingEnd ℂ) (1 + s * z) / (starRingEnd ℂ) 2 := map_div₀ (starRingEnd ℂ) _ _
      _ = _ := by simp only [map_add, map_one, map_mul, map_ofNat, hreal, hconj]
  change (Complex.normSq ((1 + s * z) / 2) : ℂ) = (2 + s * w + s * z) / 4
  calc
    _ = ((1 + s * z) / 2) * (starRingEnd ℂ) ((1 + s * z) / 2) :=
      (Complex.mul_conj _).symm
    _ = ((1 + s * z) / 2) * ((1 + s * w) / 2) := by rw [hquot]
    _ = (1 + s * w + s * z + (s * s) * (z * w)) / 4 := by ring
    _ = _ := by
      rw [hsq, hzw]
      ring

private theorem l4h1306_probability2_bridge (t₁ t₂ : ℝ) (x y : Fin 3) :
    (dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
        l4h1306_weights l4h1306_measurement 0 y t₂ x t₁ : ℂ) =
      D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.prob2 l4h1306_blocks
        D5.S3.Quantum.Dynamics.PositivePauliClockOrder.sigma
        D5.S3.Quantum.Foundation.FuchsLogarithmBasisRefutation.rho0 l4h1306_measurement 0 y t₂ x t₁ := by
  rw [l4h1306_probability2_scalar, l4h1306_two_time, Complex.ofReal_mul,
    l4h1306_probability1, l4h1306_amplitude_formula]
  let u := t₂ - t₁
  let z := Complex.exp (-(Complex.I * (u : ℂ)))
  let w := Complex.exp (Complex.I * (u : ℂ))
  have plus : (Complex.normSq ((1 + z) / 2) : ℂ) = (2 + w + z) / 4 := by
    simpa only [one_mul] using (l4h1306_interference u 1 (by simp) (by norm_num))
  have minus : (Complex.normSq ((1 - z) / 2) : ℂ) = (2 - w - z) / 4 := by
    simpa only [neg_one_mul, ← sub_eq_add_neg] using
      (l4h1306_interference u (-1) (by simp) (by norm_num))
  have diagonal :
      ((5 / 12 : ℝ) : ℂ) * (Complex.normSq ((1 + z) / 2) : ℂ) = 5 * (2 + w + z) / 48 := by
    rw [plus]
    norm_num [Complex.ofReal_div] <;> ring
  have offDiagonal :
      ((5 / 12 : ℝ) : ℂ) * (Complex.normSq ((1 - z) / 2) : ℂ) = 5 * (2 - w - z) / 48 := by
    rw [minus]
    norm_num [Complex.ofReal_div] <;> ring
  have spectator : (Complex.normSq (l4h1306_phase 2 (t₂ - t₁)) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, l4h1306_phase_norm]
    norm_num
  fin_cases x <;> fin_cases y <;>
    dsimp only [l4h1306_jointLaw, l4h1306_scalarAmplitudes] <;>
    first
    | exact diagonal
    | exact offDiagonal
    | norm_num [Complex.ofReal_div, spectator]

private theorem l4h1306_frozen_consistency (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : t₁ ≤ t₂) :
    Finset.sum Finset.univ (fun x => dephasingProb1 l4h1306_weights l4h1306_measurement x) = 1 ∧
    (∀ y, Finset.sum Finset.univ (fun x =>
      dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
        l4h1306_weights l4h1306_measurement 0 y t₂ x t₁) =
          dephasingProb1 l4h1306_weights l4h1306_measurement y) ∧
    (∀ x, Finset.sum Finset.univ (fun y =>
      dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
        l4h1306_weights l4h1306_measurement 0 y t₂ x t₁) =
          dephasingProb1 l4h1306_weights l4h1306_measurement x) := by
  obtain ⟨hn, hy, hx⟩ := l4h1306_consistency t₁ t₂ h₁ h₂
  refine ⟨?_, ?_, ?_⟩
  · apply Complex.ofReal_injective
    push_cast
    simpa only [l4h1306_probability1_bridge t₁] using hn
  · intro y
    apply Complex.ofReal_injective
    push_cast
    simpa only [l4h1306_probability2_bridge, l4h1306_probability1_bridge t₂] using hy y
  · intro x
    apply Complex.ofReal_injective
    push_cast
    simpa only [l4h1306_probability2_bridge, l4h1306_probability1_bridge t₁] using hx x

private theorem l4h1306_frozen_dependence :
    ∃ t₁ t₂ t₁' t₂' : ℝ, 0 ≤ t₁ ∧ t₁ ≤ t₂ ∧ 0 ≤ t₁' ∧ t₁' ≤ t₂' ∧
      ∃ x y, dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
          l4h1306_weights l4h1306_measurement 0 y t₂ x t₁ ≠
        dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
          l4h1306_weights l4h1306_measurement 0 y t₂' x t₁' := by
  obtain ⟨t₁, t₂, t₁', t₂', h₁, h₂, h₁', h₂', x, y, hneq⟩ := l4h1306_dependence
  refine ⟨t₁, t₂, t₁', t₂', h₁, h₂, h₁', h₂', x, y, ?_⟩
  intro heq
  apply hneq
  simpa only [l4h1306_probability2_bridge] using congrArg Complex.ofReal heq

private theorem l4h1306_non_fourier : ¬ dephasingFourierMeasurement l4h1306_measurement := by
  rintro ⟨a, c, relabel, ha, hc, hV⟩
  have ha₂ : a 2 ≠ 0 := by
    intro h
    simpa [h] using ha 2
  have hc₀ : c 0 ≠ 0 := by
    intro h
    simpa [h] using hc 0
  have hsqrt : Real.sqrt ((3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdenom : (Real.sqrt ((3 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  have hnonzero : l4h1306_measurement.val 2 0 ≠ 0 := by
    rw [hV 2 0]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero ha₂ hc₀) hdenom) (Complex.exp_ne_zero _)
  exact hnonzero (by norm_num [l4h1306_measurement_entries])

private theorem l4h1306_frozen_incompatible :
    dephasingNotFullyCompatible l4h1306_measurement := by
  refine ⟨0, 0, ?_⟩
  change
    D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector l4h1306_measurement 0 *
      Matrix.single 0 0 1 ≠
    Matrix.single 0 0 1 *
      D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation.measurementProjector l4h1306_measurement 0
  rw [l4h1306_projector_formula]
  intro heq
  have hoff := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) heq
  norm_num [l4h1306_projectors, Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_succ] at hoff

private theorem l4h1306_refutation : ¬ wishpool_target_prop := by
  intro h
  apply l4h1306_non_fourier
  refine h 3 ℂ l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors
    l4h1306_weights l4h1306_measurement 0 (by norm_num) l4h1306_evolution_zero
    l4h1306_evolution_add l4h1306_evolution_norm l4h1306_evolution_continuous
    ?_ l4h1306_bathWeights_sum ?_ ?_ ?_ ?_ ?_ l4h1306_frozen_consistency l4h1306_frozen_dependence
  · intro n
    by_cases hn : n = 0 <;> simp [l4h1306_bathWeights, hn]
  · intro n _
    simp [l4h1306_bathVectors]
  · intro j
    fin_cases j <;> norm_num [l4h1306_weights]
  · norm_num [l4h1306_weights, Fin.sum_univ_succ]
  · intro heq
    have hzero := congrFun heq (0 : Fin 3)
    norm_num [l4h1306_weights] at hzero
  · exact l4h1306_frozen_incompatible

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  l4h1306_refutation
