import FqtTranslations

/-! The third moment for arbitrary translates with distinct first coordinates.
The linear relation is normalized to have last coefficient 1. -/
namespace FqtCov
open Finset
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

def sides (a b c : F) : ℂ :=
  chi F (-a) * chi F (-b) + chi F (-b) * chi F (-c) + chi F (-c) * chi F (-a)

theorem cubic_signs (r s t x : ℂ) (hr : r^2 = 1) (hs : s^2 = 1) (ht : t^2 = 1)
    (hp : r*s*t = 1) :
    let l := r*s + s*t + t*r
    (1+r*x) * (1+s*x) * (1+t*x) = (1+l*x^2) + (l+x^2)*x := by
  dsimp only
  have e : r+s+t = r*s+s*t+t*r := by
    linear_combination s*t*hr + t*r*hs + r*s*ht - (r+s+t)*hp
  linear_combination x*e + x^3*hp

theorem ft_H_zero : ft (H (char3 F)) 0 = 0 := by
  simp only [ft, neg_zero, zero_mul, AddChar.map_zero_eq_one, mul_one]
  simpa [AddChar.sum_eq_zero_of_ne_one (char3_ne_one (F:=F))] using
    H_collapse (char3 F) (fun _ => 1) 0

theorem ft_D_product (a b c t : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (ht : t ≠ 0) (hsum : a⁻¹+b⁻¹+c⁻¹ = 1)
    (hprod : chi F (-a) * chi F (-b) * chi F (-c) = 1) :
    ft (D (char3 F)) (t*a) * ft (D (char3 F)) (t*b) * ft (D (char3 F)) (t*c) =
    let q := (Fintype.card F : ℂ)
    let e := chi F (-1)
    let l := sides a b c
    q^3 * ((1+l*e*q)*char3 F t⁻¹ + (e*l+q)*ft (H (char3 F)) t) := by
  dsimp only
  have hval (u : F) (hu : u ≠ 0) : ft (D (char3 F)) (t*u) =
      (Fintype.card F : ℂ) * (char3 F (t*u)⁻¹ * (1+chi F (-u)*(chi F t*G F))) := by
    rw [ft_D _ (mul_ne_zero ht hu), show -(t*u) = -u*t by ring, map_mul, mul_assoc (chi F (-u))]
  have hphase : char3 F (t*a)⁻¹ * char3 F (t*b)⁻¹ * char3 F (t*c)⁻¹ = char3 F t⁻¹ := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      mul_inv, mul_inv, mul_inv, ← mul_add, ← mul_add, hsum, mul_one]
  have hsq : (chi F t * G F)^2 = chi F (-1) * Fintype.card F := by
    rw [mul_pow, chi_square ht, G_sq, one_mul]
  have heq := cubic_signs _ _ _ (chi F t * G F)
    (chi_square (neg_ne_zero.mpr ha)) (chi_square (neg_ne_zero.mpr hb))
    (chi_square (neg_ne_zero.mpr hc)) hprod
  dsimp only at heq
  rw [hsq] at heq
  rw [hval _ ha, hval _ hb, hval _ hc, ft_H t ht,
    show -t = -1*t by ring, map_mul]
  calc
    _ = (Fintype.card F : ℂ)^3 *
        (char3 F (t*a)⁻¹ * char3 F (t*b)⁻¹ * char3 F (t*c)⁻¹) *
        ((1+chi F (-a)*(chi F t*G F)) * (1+chi F (-b)*(chi F t*G F)) *
        (1+chi F (-c)*(chi F t*G F))) := by ring
    _ = _ := by
      rw [hphase, heq]
      have hr := chi_square (neg_ne_zero.mpr (one_ne_zero (α := F)))
      change (Fintype.card F : ℂ)^3 * char3 F t⁻¹ *
        ((1 + sides a b c * (chi F (-1) * Fintype.card F)) +
          (sides a b c + chi F (-1) * Fintype.card F) * (chi F t * G F)) = _
      linear_combination -(Fintype.card F : ℂ)^3 * char3 F t⁻¹ * sides a b c * chi F t * G F * hr

def phi (a b : F) : F := a⁻¹ + b⁻¹ + 1

omit [Fintype F] in
theorem phi_identity (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a+b+1=0) : phi a b * a * b = -(a-b)^2 := by
  unfold phi
  have h3 : (3:F) = 0 := CharP.cast_eq_zero F 3
  field_simp
  linear_combination (a+b)*h - a*b*h3

/-- The normalized coefficients have sum of reciprocals one, and the
negative of their product is a nonzero square. -/
theorem normalized (a b : F) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a+b+1=0) (hne : a ≠ b) :
    let u := phi a b
    u ≠ 0 ∧ (u*a)⁻¹+(u*b)⁻¹+u⁻¹ = 1 ∧
    chi F (-(u*a)) * chi F (-(u*b)) * chi F (-u) = 1 := by
  have he := phi_identity a b ha hb h
  have hab := sub_ne_zero.mpr hne
  have hu : phi a b ≠ 0 := by
    intro hu
    rw [hu, zero_mul, zero_mul] at he
    exact neg_ne_zero.mpr (pow_ne_zero 2 hab) he.symm
  refine ⟨hu, ?_, ?_⟩
  · rw [mul_inv, mul_inv, ← mul_add, ← mul_add_one]
    exact inv_mul_cancel₀ hu
  · have hm : -(phi a b*a) * -(phi a b*b) * -(phi a b) = (phi a b*(a-b))^2 := by
      linear_combination -(phi a b)^2 * he
    rw [← map_mul, ← map_mul, hm, map_pow]
    exact chi_square (mul_ne_zero hu hab)

theorem generic_sum (a b z : F) (ha : a ≠ 0) (hb : b ≠ 0) (h : a+b+1=0) (hne : a ≠ b) :
    (∑ p : F × F, D (char3 F) p.1 * D (char3 F) p.2 *
      D (char3 F) (z-a*p.1-b*p.2)) =
    let q := (Fintype.card F : ℂ)
    let u := phi a b
    let l := sides (u*a) (u*b) u
    q^2 * ((1+l*chi F (-1)*q)*K (char3 F) (u*z) +
      (q^2+l*chi F (-1)*q)*H (char3 F) (u*z)) := by
  let q := (Fintype.card F : ℂ)
  let u := phi a b
  let l := sides (u*a) (u*b) u
  obtain ⟨hu, hs, hp⟩ := normalized a b ha hb h hne
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hq
  rw [triple_transform]
  let B := fun t : F => ft (D (char3 F)) (t*a) * ft (D (char3 F)) (t*b) *
    ft (D (char3 F)) t * char3 F (t*z)
  rw [← Equiv.sum_comp (Equiv.mulRight₀ u hu) B]
  have hv (t : F) (ht : t ∈ (univ : Finset F).erase 0) :
      B ((Equiv.mulRight₀ u hu) t) =
      q^3 * ((1+l*chi F (-1)*q)* char3 F (t⁻¹+(u*z)*t) +
       (chi F (-1)*l+q)*(ft (H (char3 F)) t * char3 F (t*(u*z)))) := by
    change B (t*u) = _
    unfold B
    rw [mul_assoc t u a, mul_assoc t u b, mul_assoc t u z,
      ft_D_product _ _ _ _ (mul_ne_zero hu ha) (mul_ne_zero hu hb) hu
        (mem_erase.mp ht).1 hs hp, AddChar.map_add_eq_mul, mul_comm (u*z) t]
    dsimp only [q,l,u]
    ring
  have hz : B ((Equiv.mulRight₀ u hu) 0) = 0 := by
    change B (0*u) = _
    simp [B, ft_D_zero]
  have hh := ft_inv (H (char3 F)) (u*z)
  rw [← sum_erase_add _ _ (mem_univ (0:F)), ft_H_zero, zero_mul, add_zero] at hh
  rw [← sum_erase_add _ _ (mem_univ (0:F)), hz, add_zero, sum_congr rfl hv,
    ← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, hh]
  dsimp only [K, l,u,q]
  ring

def slope (x : F) : F := (frobeniusEquiv F 3).symm (2*x)

theorem slope_inj : Function.Injective (slope (F:=F)) := by
  intro x y h
  exact mul_left_cancel₀ Char3Count.two_nz ((frobeniusEquiv F 3).symm.injective h)

theorem slope_add (x y : F) : slope (x+y) = slope x + slope y := by
  simp only [slope, mul_add, map_add]

def leftWeight (v w r : F × F) : F :=
  (slope w.1 - slope r.1) / (slope v.1 - slope w.1)
def rightWeight (v w r : F × F) : F :=
  (slope r.1 - slope v.1) / (slope v.1 - slope w.1)
def offset (v w r : F × F) : F :=
  leftWeight v w r * parameter v.1 v.2 +
  rightWeight v w r * parameter w.1 w.2 + parameter r.1 r.2

theorem weights (v w r : F × F) (hvw : v.1 ≠ w.1) :
    leftWeight v w r + rightWeight v w r + 1 = 0 ∧
    (leftWeight v w r = rightWeight v w r ↔ v.1+w.1+r.1=0) ∧
    (v.1+w.1+r.1=0 → leftWeight v w r = 1 ∧ rightWeight v w r = 1) := by
  have hd := sub_ne_zero.mpr (slope_inj.ne hvw)
  have hs : v.1+w.1+r.1=0 ↔ slope v.1 + slope w.1 + slope r.1 = 0 := by
    have h0 : slope (0:F) = 0 := by simp [slope]
    rw [← slope_add, ← slope_add]
    constructor
    · intro he; rw [he, h0]
    · intro he; exact slope_inj (he.trans h0.symm)
  have h3 : (3:F) = 0 := CharP.cast_eq_zero F 3
  unfold leftWeight rightWeight
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · rw [div_left_inj₀ hd, hs]
    constructor
    · intro he
      linear_combination he + slope r.1 * h3
    · intro he
      linear_combination he - slope r.1 * h3
  · intro he
    have h := hs.mp he
    rw [div_eq_iff hd, div_eq_iff hd]
    constructor
    · linear_combination -h + slope w.1 * h3
    · linear_combination h - slope v.1 * h3

theorem coord_plane (v w r p : F × F) (hvw : v.1 ≠ w.1) :
    coord r p = offset v w r - leftWeight v w r * coord v p - rightWeight v w r * coord w p := by
  let a := leftWeight v w r
  let b := rightWeight v w r
  have hsum : a+b+1=0 := (weights v w r hvw).1
  have hd := sub_ne_zero.mpr (slope_inj.ne hvw)
  have hlin : a*slope v.1 + b*slope w.1 + slope r.1 = 0 := by
    unfold a b leftWeight rightWeight
    field_simp
    ring
  rw [coord_affine, coord_affine, coord_affine]
  unfold offset
  unfold a b at hsum hlin
  unfold slope at hlin
  linear_combination parameter p.1 p.2 * hsum + (frobeniusEquiv F 3).symm p.1 * hlin

/-- The integer numerator of the centered, scaled moment (denominator q²). -/
def momentSum (v w r : F × F) : ℤ :=
  ∑ p, score F (totalAt v p) * score F (totalAt w p) * score F (totalAt r p)

theorem moment_line (v w r : F × F) (hvw : v.1 ≠ w.1) :
    (momentSum v w r : ℂ) =
    ∑ p : F × F, D (char3 F) p.1 * D (char3 F) p.2 *
      D (char3 F) (offset v w r - leftWeight v w r*p.1 - rightWeight v w r*p.2) := by
  simp only [momentSum, Int.cast_sum, Int.cast_mul, score_eq_D]
  have e := coords_bijective v w hvw
  refine Eq.trans ?_ (e.sum_comp (fun p => D (char3 F) p.1 * D (char3 F) p.2 *
    D (char3 F) (offset v w r - leftWeight v w r*p.1 - rightWeight v w r*p.2)))
  refine sum_congr rfl fun p _ => ?_
  rw [coord_plane v w r p hvw]

theorem moment_special (v w r : F × F) (hvw : v.1 ≠ w.1) (h : v.1+w.1+r.1=0) :
    (momentSum v w r : ℂ) =
    let q := (Fintype.card F : ℂ)
    let e := chi F (-1) * q
    let z := parameter v.1 v.2 + parameter w.1 w.2 + parameter r.1 r.2
    q^2 * ((1+3*e)*((if z = 0 then q else 0) - 1) + (3+e)*(q*chi F z)) := by
  obtain ⟨ha,hb⟩ := (weights v w r hvw).2.2 h
  rw [moment_line v w r hvw]
  simp only [offset, ha, hb, one_mul]
  exact triple_sum _

theorem moment_generic (v w r : F × F) (hvw : v.1 ≠ w.1) (hwr : w.1 ≠ r.1)
    (hrv : r.1 ≠ v.1) (h : v.1+w.1+r.1 ≠ 0) :
    (momentSum v w r : ℂ) =
    let q := (Fintype.card F : ℂ)
    let a := leftWeight v w r
    let b := rightWeight v w r
    let u := phi a b
    let l := sides (u*a) (u*b) u
    let z := u*offset v w r
    q^2 * ((1+l*chi F (-1)*q)*K (char3 F) z +
      (q^2+l*chi F (-1)*q)*H (char3 F) z) := by
  have hd := sub_ne_zero.mpr (slope_inj.ne hvw)
  have ha : leftWeight v w r ≠ 0 := div_ne_zero (sub_ne_zero.mpr (slope_inj.ne hwr)) hd
  have hb : rightWeight v w r ≠ 0 := div_ne_zero (sub_ne_zero.mpr (slope_inj.ne hrv)) hd
  obtain ⟨hs, he, _⟩ := weights v w r hvw
  rw [moment_line v w r hvw]
  exact generic_sum _ _ _ ha hb hs (mt he.mp h)


/-- The cardinality is odd and divisible by three. -/
theorem order_arithmetic :
    ∃ k n : ℤ, (Fintype.card F : ℤ) = 3*k ∧ (Fintype.card F : ℤ) = 2*n+1 := by
  obtain ⟨m, _, hm⟩ := FiniteField.card F 3
  have hd : 3 ∣ Fintype.card F := by rw [hm]; exact dvd_pow_self _ (ne_of_gt m.property)
  obtain ⟨k,hk⟩ := hd
  have ho : Odd (Fintype.card F) := by rw [hm]; exact (show Odd (3:ℕ) from ⟨1,rfl⟩).pow
  obtain ⟨n,hn⟩ := ho
  exact ⟨k,n,by exact_mod_cast hk,by exact_mod_cast hn⟩

def hTwice (b : F) : ℤ := ∑ y ∈ (univ : Finset F).filter (fun y => y^2=b), ternary y

theorem double_H (b : F) : (hTwice b : ℂ) = 2*H (char3 F) b := sum_H b

omit [CharP F 3] in
theorem sides_int (x y z : F) : ∃ n : ℤ, (n : ℂ) = sides x y z := by
  refine ⟨quadraticChar F (-x)*quadraticChar F (-y) +
    quadraticChar F (-y)*quadraticChar F (-z) +
    quadraticChar F (-z)*quadraticChar F (-x), ?_⟩
  simp only [Int.cast_add, Int.cast_mul, sides, chi_cast]

/-- No square-root estimates or integrality of K or H are needed.
Use K + q H from the actual count and 2 H from the paired trace. -/
theorem moment_congruence (v w r : F × F) (hvw : v.1 ≠ w.1)
    (hwr : w.1 ≠ r.1) (hrv : r.1 ≠ v.1) :
    ∃ m : ℤ, momentSum v w r = (Fintype.card F : ℤ)^2 * (3*m-1) := by
  let q := (Fintype.card F : ℤ)
  let e := quadraticChar F (-1)
  obtain ⟨k,n,hk,hn⟩ := order_arithmetic (F:=F)
  by_cases h : v.1+w.1+r.1 = 0
  · let z := parameter v.1 v.2 + parameter w.1 w.2 + parameter r.1 r.2
    let d := if z = 0 then (1:ℤ) else 0
    have eq : momentSum v w r =
        q^2 * ((1+3*(e*q))*(q*d-1) + (3+e*q)*(q*quadraticChar F z)) := by
      apply Int.cast_injective (α := ℂ)
      rw [moment_special v w r hvw h]
      dsimp only [d, q, z, e]
      simp only [chi_cast, Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_sub,
        Int.cast_natCast, Int.cast_one, Int.cast_ofNat, Int.cast_ite, Int.cast_zero,
        mul_ite, mul_one, mul_zero]
    refine ⟨k*d + e*q*(q*d-1) + (3+e*q)*k*quadraticChar F z, ?_⟩
    rw [eq]
    unfold q
    rw [hk]
    ring
  · let a := leftWeight v w r
    let b := rightWeight v w r
    let u := phi a b
    let z := u*offset v w r
    obtain ⟨l, hl⟩ := sides_int (u*a) (u*b) u
    let c := centered (pairs (0:F)) z
    have eq : momentSum v w r =
        q^2 * ((1+l*e*q)*c + q*n*(1-l*e)*hTwice z) := by
      apply Int.cast_injective (α := ℂ)
      rw [moment_generic v w r hvw hwr hrv h]
      have hn' : (Fintype.card F : ℂ) = 2*(n:ℂ)+1 := by exact_mod_cast hn
      dsimp only [q, e, c]
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add, Int.cast_sub,
        Int.cast_one, hl, centered_eq_D (pair_identity (0:F)), double_H, D, chi_cast]
      dsimp only [z,u,a,b]
      rw [hn']
      ring
    refine ⟨2*(pairs (0:F) z : ℤ) - k*(q-2) + l*e*k*c + k*n*(1-l*e)*hTwice z, ?_⟩
    rw [eq]
    unfold c centered q
    rw [hk]
    ring

theorem moment_nonzero (v w r : F × F) (hvw : v.1 ≠ w.1) (hwr : w.1 ≠ r.1)
    (hrv : r.1 ≠ v.1) : momentSum v w r ≠ 0 := by
  obtain ⟨m, h⟩ := moment_congruence v w r hvw hwr hrv
  rw [h]
  exact mul_ne_zero (by positivity) (by omega)

/-- Uniform joint independence with the two powers of the sample
cardinality cleared. -/
def UniformIndep3 {Ω α β γ : Type} [Fintype Ω] (X : Ω → α) (Y : Ω → β)
    (Z : Ω → γ) : Prop :=
  ∀ (f : α → ℤ) (g : β → ℤ) (h : γ → ℤ),
    (Fintype.card Ω : ℤ)^2 * (∑ p, f (X p) * g (Y p) * h (Z p)) =
      (∑ p, f (X p)) * (∑ p, g (Y p)) * (∑ p, h (Z p))

theorem UniformIndep3.pair {Ω α β γ : Type} [Fintype Ω] [Nonempty Ω]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : UniformIndep3 X Y Z) :
    UniformIndep X Y := by
  intro f g
  have he := h f g (fun _ => 1)
  simp only [mul_one, sum_const, card_univ, nsmul_eq_mul] at he
  apply mul_left_cancel₀ (by positivity : (Fintype.card Ω : ℤ) ≠ 0)
  linear_combination he

theorem UniformIndep3.rotate {Ω α β γ : Type} [Fintype Ω]
    {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} (h : UniformIndep3 X Y Z) :
    UniformIndep3 Y Z X := by
  intro f g i
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h i f g

theorem totals_not_jointly_indep (v w r : F × F) :
    ¬ UniformIndep3 (totalAt v) (totalAt w) (totalAt r) := by
  intro h
  have hvw := (total_indep_iff _ _).mp h.pair
  have hwr := (total_indep_iff _ _).mp h.rotate.pair
  have hrv := (total_indep_iff _ _).mp h.rotate.rotate.pair
  have he := h (score F) (score F) (score F)
  rw [translated_mean, zero_mul, zero_mul] at he
  exact (mul_ne_zero (by positivity : (Fintype.card (F×F) : ℤ)^2 ≠ 0)
    (moment_nonzero v w r hvw hwr hrv)) he

theorem spectra_not_jointly_indep (v w r : F × F) :
    ¬ UniformIndep3 (spectrumAt v) (spectrumAt w) (spectrumAt r) := by
  intro h
  apply totals_not_jointly_indep v w r
  rw [← spectrum_total, ← spectrum_total, ← spectrum_total]
  exact fun f g i => h (fun s => f s.sum.toNat) (fun s => g s.sum.toNat)
    (fun s => i s.sum.toNat)

omit [CharP F 3] in
/-- The character coefficient is unchanged by the normalization of the relation. -/
theorem sides_scale (x y z u : F) (hu : u ≠ 0) :
    sides (u*x) (u*y) (u*z) = chi F (x*y) + chi F (y*z) + chi F (z*x) := by
  have e (r s : F) : chi F (-(u*r)) * chi F (-(u*s)) = chi F (r*s) := by
    rw [← map_mul, show -(u*r) * -(u*s) = u^2 * (r*s) by ring, map_mul, map_pow,
      chi_square hu, one_mul]
  simp only [sides, e]

omit [CharP F 3] in
theorem sides_range (x y z : F) (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    sides x y z = -1 ∨ sides x y z = 3 := by
  rcases sq_eq_one_iff.mp (chi_square (neg_ne_zero.mpr hx)) with h₁|h₁ <;>
    rcases sq_eq_one_iff.mp (chi_square (neg_ne_zero.mpr hy)) with h₂|h₂ <;>
    rcases sq_eq_one_iff.mp (chi_square (neg_ne_zero.mpr hz)) with h₃|h₃ <;>
    norm_num [sides, h₁, h₂, h₃]

#print axioms sides_scale
#print axioms sides_range
#print axioms moment_congruence
#print axioms moment_nonzero
#print axioms totals_not_jointly_indep
#print axioms spectra_not_jointly_indep

#print axioms ft_D_product
#print axioms generic_sum
#print axioms moment_line
#print axioms moment_special
#print axioms moment_generic
end
end FqtCov
