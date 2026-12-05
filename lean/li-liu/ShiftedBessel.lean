import Conjectures.Goldbach.GrhGoldbachExceptionDensity
import MovingError

/- Adapt the published Bessel estimate to two distinct factors. The geometric
series has a common positive Fourier convention with the public module. -/
namespace SignedDensity
open MeasureTheory Set AddCircle Filter Finset GoldbachDensityCircle
open scoped Topology BigOperators
private instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
private abbrev circle := AddCircle (1:ℝ)

theorem mixed_bessel (S : Finset Nat) (F₀ F₁ V₀ V₁ : circle → ℂ)
    (h₀ : MemLp F₀ 2 haarAddCircle) (h₁ : MemLp F₁ 2 haarAddCircle)
    (v₀ : MemLp V₀ 2 haarAddCircle) (v₁ : MemLp V₁ 2 haarAddCircle)
    {A : ℝ} (a0 : 0≤A)
    (approx₀ : ∀ᵐ x ∂haarAddCircle, ‖F₀ x-V₀ x‖≤A)
    (approx₁ : ∀ᵐ x ∂haarAddCircle, ‖F₁ x-V₁ x‖≤A) :
    (∑ n∈S, ‖fourierCoeff (fun x => F₀ x*F₁ x) (n:ℤ)-
      fourierCoeff (fun x => V₀ x*V₁ x) (n:ℤ)‖^2) ≤
      2*A^2*((∫ x, ‖F₁ x‖^2 ∂haarAddCircle)+(∫ x, ‖V₀ x‖^2 ∂haarAddCircle)) := by
  let D := fun x => F₀ x*F₁ x-V₀ x*V₁ x
  let G := fun x => ‖F₁ x‖+‖V₀ x‖
  have gmem : MemLp G 2 haarAddCircle := h₁.norm.add v₀.norm
  have gpos (x : circle) : 0≤G x := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have bound : ∀ᵐ x ∂haarAddCircle, ‖D x‖≤A*‖G x‖ := by
    filter_upwards [approx₀,approx₁] with x hf hv
    rw [Real.norm_eq_abs,abs_of_nonneg (gpos x)]
    change ‖F₀ x*F₁ x-V₀ x*V₁ x‖ ≤ A*(‖F₁ x‖+‖V₀ x‖)
    rw [show F₀ x*F₁ x-V₀ x*V₁ x=(F₀ x-V₀ x)*F₁ x+V₀ x*(F₁ x-V₁ x) by ring]
    exact (norm_add_le ..).trans (by
      rw [norm_mul,norm_mul,mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right hf (norm_nonneg _))
        (by simpa only [mul_comm A] using mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
  have dmem : MemLp D 2 haarAddCircle := gmem.of_le_mul
    ((h₀.aestronglyMeasurable.mul h₁.aestronglyMeasurable).sub (v₀.aestronglyMeasurable.mul v₁.aestronglyMeasurable)) bound
  have fp := memLp_one_iff_integrable.mp (h₀.fun_mul h₁ : MemLp (fun x => F₀ x*F₁ x) 1 haarAddCircle)
  have vp := memLp_one_iff_integrable.mp (v₀.fun_mul v₁ : MemLp (fun x => V₀ x*V₁ x) 1 haarAddCircle)
  have coef (n : ℤ) : fourierCoeff D n=fourierCoeff (fun x => F₀ x*F₁ x) n-fourierCoeff (fun x => V₀ x*V₁ x) n := by
    simp only [fourierCoeff,D,smul_sub]
    exact integral_sub (fp.fourier_smul _) (vp.fourier_smul _)
  simp_rw [←coef]
  apply (nat_fourier_bessel S D dmem).trans
  have combined : (∫ x, ‖D x‖^2 ∂haarAddCircle) ≤
      ∫ x, (2*A^2)*(‖F₁ x‖^2+‖V₀ x‖^2) ∂haarAddCircle := by
    apply integral_mono_ae dmem.norm.integrable_sq ((h₁.norm.integrable_sq.add v₀.norm.integrable_sq).const_mul _)
    filter_upwards [bound] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (gpos x)] at hx
    have z := pow_le_pow_left₀ (norm_nonneg _) hx 2
    change ‖D x‖^2≤ (2*A^2)*(‖F₁ x‖^2+‖V₀ x‖^2)
    change ‖D x‖^2≤(A*(‖F₁ x‖+‖V₀ x‖))^2 at z
    nlinarith only [z,mul_nonneg (sq_nonneg A) (sq_nonneg (‖F₁ x‖-‖V₀ x‖))]
  rwa [integral_const_mul,integral_add h₁.norm.integrable_sq v₀.norm.integrable_sq] at combined

theorem shifted_bessel (S : Finset Nat) (d : circle) (F V : circle → ℂ)
    (hf : MemLp F 2 haarAddCircle) (hv : MemLp V 2 haarAddCircle)
    {A : ℝ} (a : 0≤A) (app : ∀ x, ‖F x-V x‖≤A) :
    (∑ n∈S, ‖fourierCoeff (fun x => F (x+d)*F x) (n:ℤ) -
      fourierCoeff (fun x => V (x+d)*V x) (n:ℤ)‖^2) ≤
      2*A^2*((∫ x, ‖F x‖^2 ∂haarAddCircle)+(∫ x, ‖V x‖^2 ∂haarAddCircle)) := by
  have mp := measurePreserving_add_right haarAddCircle d
  have h := mixed_bessel S (fun x => F (x+d)) F (fun x => V (x+d)) V
    (hf.comp_measurePreserving mp) hf (hv.comp_measurePreserving mp) hv a
    (.of_forall fun x => app (x+d)) (.of_forall app)
  have inv : (∫ x, ‖V (x+d)‖^2 ∂haarAddCircle) = ∫ x, ‖V x‖^2 ∂haarAddCircle :=
    integral_add_right_eq_self (μ:=haarAddCircle) (fun x => ‖V x‖^2) d
  change _ ≤ 2*A^2*((∫ x, ‖F x‖^2 ∂haarAddCircle)+(∫ x, ‖V (x+d)‖^2 ∂haarAddCircle)) at h
  rwa [inv] at h

end SignedDensity
