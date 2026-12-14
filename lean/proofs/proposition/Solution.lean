-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation

/-!
The witness in DephasingTwoClassicalityBlockRefutation.result refutes the frozen
Fourier conclusion. Its matrix model uses an equally weighted bath with two
sectors of opposite energies. Each sector produces the same one- and two-time
laws for this measurement. The bridge below uses the positive-energy sector as
a scalar Hilbert bath and proves agreement with the upstream joint laws.
-/

open scoped BigOperators
open D5.S3.Quantum.Decoherence.DephasingTwoClassicalityBlockRefutation
open D5.S3.Quantum.Foundation
open D5.S3.Quantum.Dynamics.PositivePauliClockOrder (sigma)
open D5.S3.Quantum.Information.BinaryStabilizerLocalInequivalence (s2)

open private blocks in result
open private measurement in result
open private consistency in result
open private dependence in result
open private incompatible in result
open private measurement_unitary in measurement
open private amplitude_star in measurement_unitary
open private amplitude_sq in measurement_unitary
open private one_time in consistency
open private two_time in consistency
open private jointLaw in two_time

private noncomputable def l4h1306_weights : Fin 3 → ℝ := ![1/2, 1/3, 1/6]

private noncomputable def l4h1306_bathWeights (n : ℕ) : ℝ := if n = 0 then 1 else 0

private noncomputable def l4h1306_bathVectors (_ : ℕ) : ℂ := 1

private theorem l4h1306_bathWeights_sum : HasSum l4h1306_bathWeights 1 := by
  classical
  first
  | simpa [l4h1306_bathWeights, eq_comm] using (hasSum_ite_eq (0 : ℕ) (1 : ℝ))
  | have hs : Summable l4h1306_bathWeights := by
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

private noncomputable def l4h1306_evolution (j : Fin 3) (t : ℝ) : ℂ →L[ℂ] ℂ :=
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
  simp [l4h1306_evolution_apply, norm_mul, l4h1306_phase_norm]

private theorem l4h1306_evolution_continuous (j : Fin 3) (z : ℂ) :
    Continuous (fun t => l4h1306_evolution j t z) := by
  simp only [l4h1306_evolution_apply, l4h1306_phase]
  fun_prop

private theorem l4h1306_measurement_entries (j x : Fin 3) :
    measurement.val j x = (!![s2, s2, 0; s2, -s2, 0; 0, 0, 1] :
      Matrix (Fin 3) (Fin 3) ℂ) j x := rfl

private theorem l4h1306_amplitude_mul_self : s2 * s2 = (1 / 2 : ℂ) := by
  rw [← pow_two, amplitude_sq]

private theorem l4h1306_amplitudeNorm : Complex.normSq s2 = (1 / 2 : ℝ) := by
  have h : (Complex.normSq s2 : ℂ) = (1 / 2 : ℂ) := calc
    _ = s2 * star s2 := (Complex.mul_conj s2).symm
    _ = _ := by rw [amplitude_star, l4h1306_amplitude_mul_self]
  exact_mod_cast h

private theorem l4h1306_probability1 (x : Fin 3) :
    dephasingProb1 l4h1306_weights measurement x = ![(5/12 : ℝ), 5/12, 1/6] x := by
  fin_cases x <;>
    norm_num [dephasingProb1, l4h1306_weights, Fin.sum_univ_succ, l4h1306_measurement_entries, l4h1306_amplitudeNorm]

private theorem l4h1306_probability1_bridge (t : ℝ) (x : Fin 3) :
    (dephasingProb1 l4h1306_weights measurement x : ℂ) =
      prob1 blocks sigma FuchsLogarithmBasisRefutation.rho0 measurement 0 x t := by
  rw [l4h1306_probability1, one_time]
  fin_cases x <;> norm_num [Complex.ofReal_div]

private noncomputable def l4h1306_amplitude (x y : Fin 3) (u : ℝ) : ℂ :=
  ∑ k, (star (measurement.val k y) * measurement.val k x) * l4h1306_phase k u

private theorem l4h1306_probability2_scalar (t₁ t₂ : ℝ) (x y : Fin 3) :
    dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights measurement 0 y t₂ x t₁ =
      dephasingProb1 l4h1306_weights measurement x * Complex.normSq (l4h1306_amplitude x y (t₂ - t₁)) := by
  unfold dephasingProb2 dephasingProb1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  congr 1
  rw [tsum_eq_single 0]
  · have hfactor :
        (∑ k, (star (measurement.val k y) * measurement.val k x) •
          l4h1306_evolution k (t₂ - t₁) (l4h1306_evolution j (t₁ - 0) (l4h1306_bathVectors 0))) =
          l4h1306_amplitude x y (t₂ - t₁) * l4h1306_phase j t₁ := by
      simp only [l4h1306_amplitude, Finset.sum_mul, l4h1306_evolution_apply, l4h1306_bathVectors, sub_zero, mul_one,
        smul_eq_mul]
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
  fin_cases x <;> fin_cases y <;>
    norm_num [l4h1306_amplitude, l4h1306_scalarAmplitudes, Fin.sum_univ_succ, l4h1306_measurement_entries,
      amplitude_star, star_neg, neg_mul, mul_neg, l4h1306_amplitude_mul_self, l4h1306_phase] <;> ring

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
  change (Complex.normSq ((1 + s * z) / 2) : ℂ) = (2 + s * w + s * z) / 4
  rw [← Complex.mul_conj]
  simp only [map_div, map_add, map_one, map_mul, map_ofNat, hreal, hconj]
  calc
    _ = (1 + s * w + s * z + (s * s) * (z * w)) / 4 := by ring
    _ = _ := by
      rw [hsq, hzw]
      ring

private theorem l4h1306_probability2_bridge (t₁ t₂ : ℝ) (x y : Fin 3) :
    (dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights measurement 0 y t₂ x t₁ : ℂ) =
      prob2 blocks sigma FuchsLogarithmBasisRefutation.rho0 measurement 0 y t₂ x t₁ := by
  rw [l4h1306_probability2_scalar, two_time, Complex.ofReal_mul, l4h1306_probability1, l4h1306_amplitude_formula]
  have plus := l4h1306_interference (t₂ - t₁) 1 (by simp) (by norm_num)
  have minus := l4h1306_interference (t₂ - t₁) (-1) (by simp) (by norm_num)
  simp only [one_mul] at plus
  simp only [neg_one_mul, ← sub_eq_add_neg] at minus
  have spectator : (Complex.normSq (l4h1306_phase 2 (t₂ - t₁)) : ℂ) = 1 := by
    rw [Complex.normSq_eq_norm_sq, l4h1306_phase_norm]
    norm_num
  fin_cases x <;> fin_cases y <;>
    norm_num [jointLaw, l4h1306_scalarAmplitudes, Complex.ofReal_div, plus, minus, spectator] <;> ring

private theorem l4h1306_frozen_consistency (t₁ t₂ : ℝ) (h₁ : 0 ≤ t₁) (h₂ : t₁ ≤ t₂) :
    (∑ x, dephasingProb1 l4h1306_weights measurement x) = 1 ∧
    (∀ y, (∑ x, dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights
      measurement 0 y t₂ x t₁) = dephasingProb1 l4h1306_weights measurement y) ∧
    (∀ x, (∑ y, dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights
      measurement 0 y t₂ x t₁) = dephasingProb1 l4h1306_weights measurement x) := by
  obtain ⟨hn, hy, hx⟩ := consistency t₁ t₂ h₁ h₂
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
      ∃ x y, dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights measurement 0 y t₂ x t₁ ≠
        dephasingProb2 l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights measurement 0 y t₂' x t₁' := by
  obtain ⟨t₁, t₂, t₁', t₂', h₁, h₂, h₁', h₂', x, y, hneq⟩ := dependence
  refine ⟨t₁, t₂, t₁', t₂', h₁, h₂, h₁', h₂', x, y, ?_⟩
  intro heq
  apply hneq
  simpa only [l4h1306_probability2_bridge] using congrArg Complex.ofReal heq

private theorem l4h1306_non_fourier : ¬ dephasingFourierMeasurement measurement := by
  rintro ⟨a, c, relabel, ha, hc, hV⟩
  have ha₂ : a 2 ≠ 0 := by
    intro h
    simpa [h] using ha 2
  have hc₀ : c 0 ≠ 0 := by
    intro h
    simpa [h] using hc 0
  have hsqrt : Real.sqrt ((3 : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have hdenom : (Real.sqrt ((3 : ℕ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
  have hnonzero : measurement.val 2 0 ≠ 0 := by
    rw [hV 2 0]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero ha₂ hc₀) hdenom) (Complex.exp_ne_zero _)
  exact hnonzero (by norm_num [l4h1306_measurement_entries])

private theorem l4h1306_refutation : ¬ wishpool_target_prop := by
  intro h
  apply l4h1306_non_fourier
  refine h 3 ℂ l4h1306_evolution l4h1306_bathWeights l4h1306_bathVectors l4h1306_weights measurement 0 (by norm_num)
    l4h1306_evolution_zero l4h1306_evolution_add l4h1306_evolution_norm l4h1306_evolution_continuous ?_ l4h1306_bathWeights_sum ?_
    ?_ ?_ ?_ ?_ l4h1306_frozen_consistency l4h1306_frozen_dependence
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
  · first
    | exact incompatible
    | refine ⟨0, 0, ?_⟩
      intro heq
      have hoff := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) heq
      norm_num [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_succ,
        l4h1306_measurement_entries, amplitude_star, l4h1306_amplitude_mul_self] at hoff

theorem wishpool_disproof : ¬ wishpool_target_prop :=
  l4h1306_refutation
