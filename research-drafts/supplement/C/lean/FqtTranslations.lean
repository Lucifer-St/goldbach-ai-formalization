import FqtGoldbachCovariance

/-! Two translates of the irreducible-pair count, with uniform sampling of
both original coefficients. Independence is expressed by the integral
test-function identity, clearing the denominator of each expectation. -/

namespace FqtCov
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [Fintype F] [CharP F 3]

/-- The parameter of the original target in the paper. -/
def parameter (c d : F) : F := (frobeniusEquiv F 3).symm (c^2 - d) - c

theorem parameter_eq (c d : F) : (parameter c d + c)^3 = c^2 - d := by
  rw [parameter, sub_add_cancel, frobeniusEquiv_symm_pow_p]

theorem parameter_bijective (c : F) : Function.Bijective (parameter c) := by
  refine Finite.injective_iff_bijective.mp fun d e h => ?_
  have h' := parameter_eq c d
  rw [h, parameter_eq] at h'
  linear_combination h'

/-- Actual count at the original coefficients, expressed through the same
one-dimensional function at every linear coefficient. -/
theorem R_parameter (c d : F) : Char3Count.R c d = pairs 0 (parameter c d) := by
  have e : Char3Count.R c d = pairs c (parameter c d) := by
    unfold pairs
    rw [parameter_eq, sub_sub_cancel]
    rfl
  rw [e]
  have h₁ := pair_identity c (parameter c d)
  have h₂ := pair_identity 0 (parameter c d)
  omega

def coord (v p : F × F) : F := parameter (p.1 + v.1) (p.2 + v.2)
def totalAt (v p : F × F) : ℕ := Char3Count.R (p.1 + v.1) (p.2 + v.2)

/-- The affine formula in the two independent field coordinates. -/
theorem coord_affine (v p : F × F) :
    coord v p = parameter p.1 p.2 + (frobeniusEquiv F 3).symm (2*v.1) *
      (frobeniusEquiv F 3).symm p.1 + parameter v.1 v.2 := by
  unfold coord parameter
  rw [show (p.1 + v.1)^2 - (p.2 + v.2) =
    (p.1^2 - p.2) + (2*v.1)*p.1 + (v.1^2-v.2) by ring]
  rw [map_add, map_add, map_mul]
  ring

theorem coords_bijective (v w : F × F) (h : v.1 ≠ w.1) :
    Function.Bijective (fun p => (coord v p, coord w p)) := by
  refine Finite.injective_iff_bijective.mp fun p r e => ?_
  obtain ⟨hv, hw⟩ := Prod.mk.inj e
  rw [coord_affine, coord_affine] at hv hw
  let t := (frobeniusEquiv F 3).symm
  have hne : t (2*v.1) - t (2*w.1) ≠ 0 :=
    sub_ne_zero.mpr (fun he => h (mul_left_cancel₀ Char3Count.two_nz (t.injective he)))
  have hz : (t (2*v.1) - t (2*w.1)) * (t p.1 - t r.1) = 0 := by
    unfold t
    linear_combination hv - hw
  have hp := t.injective (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne))
  rw [hp] at hv
  exact Prod.ext hp ((parameter_bijective r.1).injective
    (add_right_cancel (add_right_cancel hv)))

/-- Uniform finite independence, tested against all integer-valued functions.
Taking indicators gives the usual event-count formulation. -/
def UniformIndep {Ω α β : Type} [Fintype Ω] (X : Ω → α) (Y : Ω → β) : Prop :=
  ∀ (f : α → ℤ) (g : β → ℤ),
    (Fintype.card Ω : ℤ) * (∑ p, f (X p) * g (Y p)) =
      (∑ p, f (X p)) * (∑ p, g (Y p))

theorem UniformIndep.comp {Ω α β γ δ : Type} [Fintype Ω] {X : Ω → α} {Y : Ω → β}
    (h : UniformIndep X Y) (a : α → γ) (b : β → δ) :
    UniformIndep (fun p => a (X p)) (fun p => b (Y p)) :=
  fun f g => h (f ∘ a) (g ∘ b)

theorem coords_indep (v w : F × F) (h : v.1 ≠ w.1) :
    UniformIndep (coord v) (coord w) := by
  intro f g
  have e := coords_bijective v w h
  rw [e.sum_comp (fun p => f p.1 * g p.2), e.sum_comp (fun p => f p.1),
    e.sum_comp (fun p => g p.2)]
  simp only [Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← mul_sum,
    ← sum_mul, sum_const, card_univ, nsmul_eq_mul]
  ring

theorem coord_sum (v : F × F) (f : F → ℤ) :
    (∑ p, f (coord v p)) = (Fintype.card F : ℤ) * ∑ b, f b := by
  rw [Fintype.sum_prod_type]
  have row (c : F) : (∑ d, f (coord v (c,d))) = ∑ b, f b :=
    ((parameter_bijective (c + v.1)).comp (Equiv.addRight v.2).bijective).sum_comp f
  simp only [row, sum_const, card_univ, nsmul_eq_mul]

def score (F : Type) [Fintype F] (n : ℕ) : ℤ :=
  6 * (n : ℤ) - ((Fintype.card F : ℤ) - 1)^2

theorem totalAt_eq (v p : F × F) : totalAt v p = pairs 0 (coord v p) :=
  R_parameter _ _

theorem translated_mean (v : F × F) :
    (∑ p, score F (totalAt v p)) = 0 := by
  simp_rw [totalAt_eq]
  change (∑ p, centered (pairs (0:F)) (coord v p)) = 0
  rw [coord_sum, pair_mean, mul_zero]

/-- Both coefficients sampled. The shift in the parameter is the cube
root of the negative displacement of the constant coefficient. -/
theorem translated_covariance (v w : F × F) (h : v.1 = w.1) :
    (∑ p, score F (totalAt v p) * score F (totalAt w p)) =
    let q := (Fintype.card F : ℤ)
    let t := (frobeniusEquiv F 3).symm (v.2 - w.2)
    q^2 * ((q+1) * ((if t = 0 then q else 0) - 1) +
      q * (quadraticChar F t + quadraticChar F (-t))) := by
  let t := (frobeniusEquiv F 3).symm (v.2 - w.2)
  have shift (p : F × F) : coord w p = coord v p + t := by
    unfold coord parameter t
    simp only [h, map_sub, map_add]
    ring
  simp_rw [totalAt_eq, shift]
  change (∑ p, centered (pairs (0:F)) (coord v p) * centered (pairs 0) (coord v p + t)) = _
  rw [coord_sum v (fun b => centered (pairs (0:F)) b * centered (pairs 0) (b+t))]
  rw [pair_covariance]
  dsimp only [t]
  ring

theorem total_indep_iff (v w : F × F) :
    UniformIndep (totalAt v) (totalAt w) ↔ v.1 ≠ w.1 := by
  constructor
  · intro e h
    have z := e (score F) (score F)
    rw [translated_mean, zero_mul, translated_covariance v w h] at z
    let q := (Fintype.card F : ℤ)
    let t := (frobeniusEquiv F 3).symm (v.2 - w.2)
    have hq : 1 < q := by unfold q; exact_mod_cast Fintype.one_lt_card (α := F)
    have nq : q ≠ 0 := by omega
    have nc : (Fintype.card (F × F) : ℤ) ≠ 0 := by positivity
    have hz := (mul_eq_zero.mp ((mul_eq_zero.mp z).resolve_left nc)).resolve_left
      (pow_ne_zero 2 nq)
    have hd : q ∣ (1:ℤ) := by
      by_cases ht : t = 0
      · refine ⟨q + (quadraticChar F t + quadraticChar F (-t)), ?_⟩
        rw [ite_eq_left ht] at hz
        linear_combination -hz
      · refine ⟨-1 + (quadraticChar F t + quadraticChar F (-t)), ?_⟩
        rw [ite_eq_right ht] at hz
        linear_combination -hz
    exact (not_le.mpr hq) (Int.le_of_dvd zero_lt_one hd)
  · intro h
    simp_rw [show totalAt v = fun p => pairs 0 (coord v p) from funext (totalAt_eq v),
      show totalAt w = fun p => pairs 0 (coord w p) from funext (totalAt_eq w)]
    exact (coords_indep v w h).comp (pairs 0) (pairs 0)

#print axioms R_parameter
#print axioms coord_affine
#print axioms coords_bijective
#print axioms coords_indep
#print axioms translated_mean
#print axioms translated_covariance
#print axioms total_indep_iff
end
end FqtCov

/-! Relative slice vectors, their multiplicity spectra, and independence.
The local formula is a ternary-trace sum over the field. It applies to
the original irreducibility test, before any Fourier expansion. -/

namespace FqtCov
open Finset Char3Count
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

/-- Formula for individual eligible slices in the parameter of the paper. -/
theorem slice_trace (c d a : F) (ha : a ≠ 0) :
    6 * sliceSize c d (c + a^2) =
      2 * ((Fintype.card F : ℤ)-1) +
      (∑ z : F, Char3Slices.r (a+(parameter c d-z^2)/a)) +
      Char3Slices.r (a + parameter c d/a) := by
  have h4 : (4:F) = 1 := by linear_combination (CharP.cast_eq_zero F 3)
  have h := Char3Slices.traced_slice Char3Slices.r Char3Slices.r_add_cube
    (fun z => by unfold Char3Slices.r; split <;> simp) Char3Slices.sum_r
    c d (parameter c d + c) a (parameter_eq c d) ha
  simpa only [sliceSize, good, quad, CubicSlices.quad_irred_iff _ _ two_nz, h4, one_mul,
    irred_on_slice, Char3Slices.shift_scale a _ ha, Char3Slices.not_image_iff,
    add_sub_cancel_right] using h

/-- All relative labels, including the forced zero slices, are retained. -/
def relative (c d : F) (w : F) := sliceSize c d (c+w)

/-- A representation using one canonical target for each parameter. -/
theorem relative_parameter (c d : F) :
    relative c d = relative 0 (-(parameter c d)^3) := by
  have he : parameter 0 (-(parameter c d)^3) = parameter c d := by
    simp [parameter, frobeniusEquiv_symm_pow]
  funext w
  by_cases hw : ∃ a : F, a ≠ 0 ∧ w = a^2
  · obtain ⟨a, ha, rfl⟩ := hw
    unfold relative
    have h₁ := slice_trace c d a ha
    have h₂ := slice_trace 0 (-(parameter c d)^3) a ha
    rw [he] at h₂
    omega
  · unfold relative
    rw [sliceSize_zero (c := c) (d := d) (a := c+w) (by simpa using hw),
      sliceSize_zero (c := 0) (d := -(parameter c d)^3) (a := 0+w) (by simpa using hw)]

/-- The spectrum as a multiset. Its count of j is the multiplicity of j. -/
def spectrumOf (s : F → ℤ) := (univ : Finset F).val.map s

/-- Summing the multiset recovers the actual pair count. -/
theorem spectrum_sum (c d : F) :
    (spectrumOf (relative c d)).sum = (R c d : ℤ) := by
  rw [R_sliced]
  change (∑ w, sliceSize c d (c+w)) = _
  exact Equiv.sum_comp (Equiv.addLeft c) (sliceSize c d)

def relativeAt (v p : F × F) : F → ℤ := relative (p.1 + v.1) (p.2 + v.2)
def spectrumAt (v p : F × F) : Multiset ℤ := spectrumOf (relativeAt v p)

theorem spectrum_total (v : F × F) :
    (fun p => (spectrumAt v p).sum.toNat) = totalAt v := by
  funext p
  unfold spectrumAt relativeAt totalAt
  rw [spectrum_sum, Int.toNat_natCast]

theorem relative_indep_iff (v w : F × F) :
    UniformIndep (relativeAt v) (relativeAt w) ↔ v.1 ≠ w.1 := by
  constructor
  · intro h
    apply (total_indep_iff v w).mp
    rw [← spectrum_total v, ← spectrum_total w]
    exact h.comp (fun s => (spectrumOf s).sum.toNat) (fun s => (spectrumOf s).sum.toNat)
  · intro h
    let canon : F → F → ℤ := fun b => relative 0 (-b^3)
    have hc (a : F × F) : relativeAt a = fun p => canon (coord a p) :=
      funext (fun p => relative_parameter _ _)
    rw [hc, hc]
    exact (coords_indep v w h).comp canon canon

theorem spectrum_indep_iff (v w : F × F) :
    UniformIndep (spectrumAt v) (spectrumAt w) ↔ v.1 ≠ w.1 := by
  constructor
  · intro h
    apply (total_indep_iff v w).mp
    rw [← spectrum_total v, ← spectrum_total w]
    exact h.comp (fun s => s.sum.toNat) (fun s => s.sum.toNat)
  · intro h
    exact ((relative_indep_iff v w).mpr h).comp spectrumOf spectrumOf

#print axioms slice_trace
#print axioms relative_parameter
#print axioms spectrum_sum
#print axioms relative_indep_iff
#print axioms spectrum_indep_iff

end
end FqtCov

/-! Fourier transform for the paper's two statistics. We use the verified
cross-correlation KH to obtain the transform of H from that of K. -/
namespace FqtCov
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

def chi (F : Type) [Field F] [Fintype F] : MulChar F ℂ :=
  (quadraticChar F).ringHomComp (Int.castRingHom ℂ)

omit [CharP F 3] in
theorem chi_cast (x : F) : chi F x = (quadraticChar F x : ℂ) := rfl

omit [CharP F 3] in
theorem chi_square {x : F} (hx : x ≠ 0) : chi F x ^ 2 = 1 := by
  rw [chi_cast]
  exact_mod_cast quadraticChar_sq_one hx

theorem chi_quadratic (F : Type) [Field F] [Fintype F] : (chi F).IsQuadratic :=
  (quadraticChar_isQuadratic F).comp _

def G (F : Type) [Field F] [Fintype F] [CharP F 3] : ℂ := gaussSum (chi F) (char3 F)

theorem G_sq : G F ^ 2 = chi F (-1) * Fintype.card F := by
  apply gaussSum_sq _ (chi_quadratic F) (AddChar.IsPrimitive.of_ne_one char3_ne_one)
  exact (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) (Int.cast_injective (α := ℂ))).mpr
    (quadraticChar_ne_one (by rw [ringChar.eq F 3]; decide))

def ft (f : F → ℂ) (t : F) := ∑ x : F, f x * char3 F (-t*x)

theorem ft_inv (f : F → ℂ) (b : F) :
    ∑ t : F, ft f t * char3 F (t*b) = (Fintype.card F : ℂ) * f b := by
  simp only [ft, sum_mul]
  rw [sum_comm]
  have e (x t : F) : f x * char3 F (-t*x) * char3 F (t*b) =
      f x * char3 F (t*(b-x)) := by
    rw [mul_assoc, ← AddChar.map_add_eq_mul, show -t*x+t*b = t*(b-x) by ring]
  simp only [e, ← mul_sum, ortho _ char3_ne_one, sub_eq_zero, mul_ite, mul_zero]
  simp [mul_comm]

theorem ft_chi (t : F) (ht : t ≠ 0) : ft (chi F) t = chi F (-t) * G F := by
  have e := gaussSum_mulShift_eq (chi F) (char3 F) (Units.mk0 (-t) (neg_ne_zero.mpr ht))
  rw [(chi_quadratic F).inv] at e
  exact e

theorem ft_K (t : F) (ht : t ≠ 0) :
    ft (K (char3 F)) t = (Fintype.card F : ℂ) * char3 F t⁻¹ := by
  simp only [ft, K, sum_mul]
  rw [sum_comm]
  have e (x u : F) : char3 F (u⁻¹+x*u) * char3 F (-t*x) =
      char3 F u⁻¹ * char3 F (x*(u-t)) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp only [e, ← mul_sum, ortho _ char3_ne_one, sub_eq_zero, mul_ite, mul_zero]
  simp [ht, mul_comm]

theorem ft_corr (f g : F → ℂ) (t : F) :
    ft (fun h => ∑ b, f b * g (b+h)) t = ft f (-t) * ft g t := by
  unfold ft
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft b) (fun z =>
    f b * char3 F (- -t*b) * (g z * char3 F (-t*z)))]
  refine sum_congr rfl fun h _ => ?_
  change f b * g (b+h) * char3 F (-t*h) =
    f b * char3 F (- -t*b) * (g (b+h) * char3 F (-t*(b+h)))
  rw [mul_mul_mul_comm (f b) (char3 F _), ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem ft_H (t : F) (ht : t ≠ 0) :
    ft (H (char3 F)) t = char3 F t⁻¹ * (chi F (-t) * G F) := by
  have e := ft_corr (K (char3 F)) (H (char3 F)) t
  have e' (h : F) : (∑ b, K (char3 F) b * H (char3 F) (b+h)) =
      (Fintype.card F : ℂ) * chi F h := KH _ char3_ne_one h
  simp_rw [e'] at e
  rw [ft_K _ (neg_ne_zero.mpr ht), inv_neg] at e
  have hscale : ft (fun h => (Fintype.card F : ℂ) * chi F h) t =
      (Fintype.card F : ℂ) * ft (chi F) t := by
    simp only [ft, mul_sum, mul_assoc]
  rw [hscale, ft_chi t ht, mul_assoc] at e
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have eq := mul_left_cancel₀ hq e
  rw [eq, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, one_mul]

theorem ft_D (t : F) (ht : t ≠ 0) :
    ft (D (char3 F)) t = (Fintype.card F : ℂ) *
      (char3 F t⁻¹ * (1 + chi F (-t) * G F)) := by
  have e : ft (D (char3 F)) t = ft (K (char3 F)) t +
      (Fintype.card F : ℂ) * ft (H (char3 F)) t := by
    simp only [ft, D, add_mul, sum_add_distrib, mul_sum, mul_assoc]
  rw [e, ft_K t ht, ft_H t ht]
  ring

theorem ft_D_zero : ft (D (char3 F)) 0 = 0 := by
  simpa [ft] using mean_zero _ (char3_ne_one (F := F))

#print axioms G_sq
#print axioms ft_inv
#print axioms ft_K
#print axioms ft_H
#print axioms ft_D
end
end FqtCov

/-! Three-point moment for translates on a nonvertical arithmetic
progression, with all expectations cleared. -/
namespace FqtCov
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

/-- A line constraint on the three parameters leaves one frequency. -/
theorem triple_transform (f : F → ℂ) (a b z : F) :
    (Fintype.card F : ℂ) * (∑ p : F × F, f p.1 * f p.2 * f (z-a*p.1-b*p.2)) =
    ∑ t : F, ft f (t*a) * ft f (t*b) * ft f t * char3 F (t*z) := by
  have e (p : F × F) :
      (Fintype.card F : ℂ) * (f p.1 * f p.2 * f (z-a*p.1-b*p.2)) =
      ∑ t : F, f p.1 * char3 F (-(t*a)*p.1) *
        (f p.2 * char3 F (-(t*b)*p.2)) * ft f t * char3 F (t*z) := by
    rw [mul_left_comm, ← ft_inv, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [show t*(z-a*p.1-b*p.2) = -(t*a)*p.1 + -(t*b)*p.2 + t*z by ring,
      AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
    ring
  rw [mul_sum, sum_congr rfl (fun p _ => e p), sum_comm]
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_mul, ← sum_mul, Fintype.sum_prod_type]
  simp only [← sum_mul, ← mul_sum, ft]

theorem char3_cube (u : F) : char3 F u ^ 3 = 1 := by
  have h : u+u+u = 0 := by linear_combination u * (CharP.cast_eq_zero F 3)
  rw [pow_succ, sq, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
    h, AddChar.map_zero_eq_one]

theorem ft_D_cube (t : F) (ht : t ≠ 0) :
    ft (D (char3 F)) t ^ 3 =
    let q := (Fintype.card F : ℂ)
    let e := chi F (-1) * q
    q^3 * ((1 + 3*e) + (3+e) * ft (chi F) t) := by
  dsimp only
  rw [ft_D _ ht, mul_pow, mul_pow, char3_cube, one_mul, ft_chi _ ht]
  have h : (chi F (-t) * G F)^2 = chi F (-1) * Fintype.card F := by
    rw [mul_pow, chi_square (neg_ne_zero.mpr ht), G_sq, one_mul]
  rw [← h]
  ring

theorem ft_chi_zero : ft (chi F) 0 = 0 := by
  have h : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  simp only [ft, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one, chi_cast,
    ← Int.cast_sum, quadraticChar_sum_zero h, Int.cast_zero]

/-- All slopes summing to zero give the same moment at a given sum z of
the three offsets. -/
theorem triple_sum (z : F) :
    (∑ p : F × F, D (char3 F) p.1 * D (char3 F) p.2 *
      D (char3 F) (z-p.1-p.2)) =
    let q := (Fintype.card F : ℂ)
    let e := chi F (-1) * q
    q^2 * ((1+3*e) * ((if z = 0 then q else 0) - 1) +
      (3+e) * (q * chi F z)) := by
  let q := (Fintype.card F : ℂ)
  let e := chi F (-1) * q
  have h := triple_transform (D (char3 F)) 1 1 z
  simp only [one_mul, mul_one, ← sq, ← pow_succ] at h
  have hq : (Fintype.card F : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [h, ← sum_erase_add _ _ (mem_univ (0:F)), ft_D_zero]
  have he (t : F) (ht : t ∈ (univ : Finset F).erase 0) :
      ft (D (char3 F)) t ^ 3 * char3 F (t*z) =
      q^3 * ((1+3*e) * char3 F (t*z) + (3+e) * (ft (chi F) t * char3 F (t*z))) := by
    rw [ft_D_cube _ (mem_erase.mp ht).1]
    unfold e q
    ring
  have hs := ft_inv (chi F) z
  rw [← sum_erase_add _ _ (mem_univ (0:F)), ft_chi_zero, zero_mul, add_zero] at hs
  rw [sum_congr rfl he, ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum,
    ortho_star _ char3_ne_one, hs]
  dsimp only [e,q]
  ring

theorem coord_progression (v p : F × F) :
    coord (-v) p = -((frobeniusEquiv F 3).symm v.1)^2 - coord 0 p - coord v p := by
  rw [coord_affine, coord_affine, coord_affine]
  simp only [Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero, parameter,
    map_sub, map_neg, map_pow, map_mul, map_zero, map_ofNat, neg_sq]
  let y := (frobeniusEquiv F 3).symm
  have h : (3:F) = 0 := CharP.cast_eq_zero F 3
  linear_combination ((y p.1)^2 - y p.2 - p.1 + (y v.1)^2) * h

theorem triple_neg_sq (x : F) (hx : x ≠ 0) :
    (∑ p : F × F, D (char3 F) p.1 * D (char3 F) p.2 *
      D (char3 F) (-x^2-p.1-p.2)) =
    (Fintype.card F : ℂ)^2 * ((Fintype.card F : ℂ)^2 - 1) := by
  rw [triple_sum]
  dsimp only
  rw [ite_eq_right (neg_ne_zero.mpr (pow_ne_zero 2 hx)), ← neg_one_mul (x^2),
    map_mul, map_pow, chi_square hx]
  have e := chi_square (neg_ne_zero.mpr (one_ne_zero (α := F)))
  linear_combination (Fintype.card F : ℂ)^4 * e

theorem score_eq_D (v p : F × F) :
    (score F (totalAt v p) : ℂ) = D (char3 F) (coord v p) := by
  rw [totalAt_eq]
  exact centered_eq_D (pair_identity 0) _

/-- For the real irreducible-pair count R, the average of the product
of the three centered counts is (q²−1)/216. -/
theorem progression_moment (v : F × F) (hv : v.1 ≠ 0) :
    (∑ p, score F (totalAt 0 p) * score F (totalAt v p) * score F (totalAt (-v) p)) =
    (Fintype.card F : ℤ)^2 * ((Fintype.card F : ℤ)^2 - 1) := by
  apply Int.cast_injective (α := ℂ)
  simp only [Int.cast_sum, Int.cast_mul, score_eq_D, Int.cast_pow, Int.cast_sub,
    Int.cast_natCast, Int.cast_one, coord_progression v]
  let x := (frobeniusEquiv F 3).symm v.1
  have hx : x ≠ 0 := (map_ne_zero _).mpr hv
  have e := coords_bijective 0 v (Ne.symm hv)
  exact (e.sum_comp (fun p => D (char3 F) p.1 * D (char3 F) p.2 *
    D (char3 F) (-x^2-p.1-p.2))).trans (triple_neg_sq x hx)

#print axioms triple_transform
#print axioms ft_D_cube
#print axioms triple_sum
#print axioms coord_progression
#print axioms progression_moment
end
end FqtCov
