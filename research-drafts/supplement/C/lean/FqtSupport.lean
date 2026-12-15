import FqtTranslations

/-! Character formula for individual slices, support and absolute labels. -/
namespace FqtCov
open Finset Char3Count
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

theorem quadratic_sum (u : F) (hu : u ≠ 0) :
    ∑ z : F, char3 F (u*z^2) = chi F u * G F := by
  have hF : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
  have hs (y : F) :
      (∑ z ∈ univ.filter (fun z : F => z^2=y), char3 F (u*z^2)) =
        (chi F y + 1) * char3 F (u*y) := by
    have hc : ((univ.filter (fun z : F => z^2=y)).card : ℂ) = chi F y + 1 := by
      rw [chi_cast]
      have e : ((univ.filter (fun z : F => z^2=y)).card : ℤ) = quadraticChar F y + 1 := by
        simpa using quadraticChar_card_sqrts hF y
      exact_mod_cast e
    calc
      _ = ∑ _z ∈ univ.filter (fun z : F => z^2=y), char3 F (u*y) := by
        refine sum_congr rfl fun z hz => ?_
        rw [(mem_filter.mp hz).2]
      _ = _ := by rw [sum_const, nsmul_eq_mul, hc]
  have hzero : (∑ y : F, char3 F (u*y)) = 0 := by
    simp_rw [mul_comm u]
    exact (ortho (char3 F) char3_ne_one u).trans (ite_eq_right hu)
  calc
    _ = ∑ y : F, ∑ z ∈ univ.filter (fun z : F => z^2=y), char3 F (u*z^2) := by
      symm
      apply sum_fiberwise_of_maps_to (g:=fun z : F => z^2)
      simp
    _ = _ := by
      simp only [hs, add_mul, one_mul, sum_add_distrib, hzero, add_zero]
      simpa only [ft, neg_neg] using ft_chi (-u) (neg_ne_zero.mpr hu)

omit [CharP F 3] in
theorem chi_inv (a : F) (ha : a ≠ 0) : chi F a⁻¹ = chi F a := by
  have e := chi_square ha
  apply mul_left_cancel₀ (show chi F a ≠ 0 from by
    intro h; rw [h] at e; norm_num at e)
  rw [← map_mul, mul_inv_cancel₀ ha, map_one, ← sq, e]

def wave (b a : F) : ℂ :=
  chi F a * G F * (chi F (-1) * char3 F (a+b/a) + char3 F (-(a+b/a)))

theorem wave_sum (b a : F) (ha : a ≠ 0) :
    ((∑ z : F, Char3Slices.r (a+(b-z^2)/a) : ℤ) : ℂ) = wave b a := by
  have er (z : F) : (Char3Slices.r (a+(b-z^2)/a) : ℂ) =
      char3 F (a+b/a) * char3 F ((-a⁻¹)*z^2) +
      char3 F (-(a+b/a)) * char3 F (a⁻¹*z^2) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
      show a+b/a+ -a⁻¹*z^2 = a+(b-z^2)/a by simp only [div_eq_mul_inv]; ring,
      show -(a+b/a)+a⁻¹*z^2 = -(a+(b-z^2)/a) by simp only [div_eq_mul_inv]; ring]
    exact ternary_char _
  rw [Int.cast_sum]
  simp only [er, sum_add_distrib, ← mul_sum, quadratic_sum _ (inv_ne_zero ha),
    quadratic_sum _ (neg_ne_zero.mpr (inv_ne_zero ha))]
  unfold wave
  rw [← neg_one_mul (a⁻¹), map_mul, chi_inv a ha]
  ring

/-- D(a) in the paper, represented as an integer using the actual count. -/
def correction (c d a : F) : ℤ :=
  6*sliceSize c d (c+a^2) - 2*((Fintype.card F : ℤ)-1) -
    ternary (a+parameter c d/a)

theorem slice_character (c d a : F) (ha : a ≠ 0) :
    (correction c d a : ℂ) = wave (parameter c d) a := by
  have e : correction c d a =
      ∑ z : F, Char3Slices.r (a+(parameter c d-z^2)/a) := by
    unfold correction
    rw [slice_trace c d a ha]
    rw [show ternary (a+parameter c d/a) = Char3Slices.r (a+parameter c d/a) by rfl]
    ring
  rw [e, wave_sum _ _ ha]

theorem correction_square (c d a : F) (ha : a ≠ 0) :
    (correction c d a)^2 = (Fintype.card F : ℤ) *
      (quadraticChar F (-1)*(ternary (a+parameter c d/a)^2 - 2) + 2) := by
  apply Int.cast_injective (α:=ℂ)
  simp only [Int.cast_pow, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    Int.cast_ofNat, slice_character _ _ _ ha, ternary_char, ← chi_cast]
  unfold wave
  rw [mul_pow, mul_pow, chi_square ha, G_sq, one_mul]
  let x := char3 F (a+parameter c d/a)
  let y := char3 F (-(a+parameter c d/a))
  have hxy : x*y=1 := by
    unfold x y
    rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
  have he := chi_square (neg_ne_zero.mpr (one_ne_zero (α := F)))
  change chi F (-1) * (Fintype.card F : ℂ) * (chi F (-1)*x+y)^2 =
    (Fintype.card F : ℂ) * (chi F (-1)*((x+y)^2-2) + 2)
  rcases sq_eq_one_iff.mp he with h|h
  · rw [h]
    ring
  · rw [h]
    linear_combination 4*(Fintype.card F : ℂ)*hxy

theorem slice_pos (c d a : F) (ha : a ≠ 0) (hq : 9 ≤ Fintype.card F) :
    0 < sliceSize c d (c+a^2) := by
  have hq' : (9:ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  have h := correction_square c d a ha
  unfold correction at h
  by_contra! hn
  have hzero : sliceSize c d (c+a^2) = 0 :=
    le_antisymm hn (by unfold sliceSize; positivity)
  rw [hzero] at h
  have ht : ternary (a+parameter c d/a) = 2 ∨ ternary (a+parameter c d/a) = -1 := by
    unfold ternary
    split <;> simp
  rcases ht with hr|hr <;>
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero (α:=F))) with he|he <;>
    rw [hr, he] at h <;> nlinarith

def eligible (c : F) : Finset F :=
  (univ.erase (0:F)).image (fun a => c+a^2)

omit [CharP F 3] in
theorem eligible_iff (c u : F) : u ∈ eligible c ↔ ∃ a : F, a ≠ 0 ∧ u=c+a^2 := by
  simp [eligible, eq_comm]

theorem slice_support (c d : F) (hq : 9 ≤ Fintype.card F) :
    (univ.filter (fun u => 0 < sliceSize c d u)) = eligible c := by
  ext u
  rw [mem_filter_univ, eligible_iff]
  constructor
  · intro h
    by_contra he
    rw [sliceSize_zero he] at h
    exact lt_irrefl _ h
  · rintro ⟨a, ha, rfl⟩
    exact slice_pos c d a ha hq

theorem double_eligible {M : Type} [AddCommMonoid M] (c : F) (f : F → M) :
    (∑ a ∈ univ.erase (0:F), f (c+a^2)) = ∑ u ∈ eligible c, (2:ℕ) • f u := by
  have hm : ∀ a ∈ univ.erase (0:F), c+a^2 ∈ eligible c :=
    fun a ha => (eligible_iff _ _).mpr ⟨a, (mem_erase.mp ha).1, rfl⟩
  rw [← sum_fiberwise_of_maps_to' (g:=fun a : F => c+a^2) hm f]
  apply sum_congr rfl
  intro u hu
  obtain ⟨a, ha, e⟩ := (eligible_iff _ _).mp hu
  rw [sum_const, fiber_card _ _ ha e]

theorem eligible_card (c : F) :
    2 * (eligible c).card = Fintype.card F - 1 := by
  have h := double_eligible c (fun _ => (1:ℕ))
  simpa [card_erase_of_mem, mul_comm] using h.symm

/-- The number of forced zero labels, whether or not accidental zeros occur. -/
theorem forced_zeros (c : F) : 2 * (univ \ eligible c).card = Fintype.card F + 1 := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  have h := eligible_card c
  have hq := Fintype.card_pos (α:=F)
  omega

/-- In characteristic three the coefficient (q-1)/2 equals one. -/
theorem support_sum (c : F) (hq : 9 ≤ Fintype.card F) :
    ∑ u ∈ eligible c, u = c := by
  have hsum := double_eligible c id
  have h2 : (2:F) = -1 := by linear_combination (CharP.cast_eq_zero F 3)
  have hcard : (Fintype.card F : F) = 0 := by
    obtain ⟨n,_,h⟩ := FiniteField.card F 3
    exact (CharP.cast_eq_zero_iff F 3 _).mpr (by rw [h]; exact dvd_pow_self _ (ne_of_gt n.property))
  have hz : (∑ a ∈ univ.erase (0:F), a^2) = 0 := by
    have h := sum_erase_add univ (fun a : F => a^2) (mem_univ (0:F))
    rw [FiniteField.sum_pow_lt_card_sub_one F 2 (by omega)] at h
    simpa only [sq, zero_mul, add_zero] using h
  simp only [id_eq, Nat.cast_ofNat, sum_add_distrib, hz, add_zero, sum_const,
    card_erase_of_mem (mem_univ _), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card F),
    Nat.cast_one, hcard] at hsum
  simp only [two_mul, sum_add_distrib] at hsum
  linear_combination hsum + (∑ u ∈ eligible c, u)*h2

def absoluteAt (v p : F × F) (u : F) := sliceSize (p.1+v.1) (p.2+v.2) u

def recover (s : F → ℤ) := ∑ u ∈ univ.filter (fun u => 0 < s u), u

theorem absolute_recover (v p : F × F) (hq : 9 ≤ Fintype.card F) :
    recover (absoluteAt v p) = p.1 + v.1 := by
  unfold recover absoluteAt
  rw [slice_support _ _ hq, support_sum _ hq]

theorem absolute_dependent (v w : F × F) (hq : 9 ≤ Fintype.card F) :
    ¬ UniformIndep (absoluteAt v) (absoluteAt w) := by
  intro h
  have e := h (fun s => if recover s = v.1 then 1 else 0)
    (fun s => if recover s = w.1 then 1 else 0)
  have e' (a p : F × F) : recover (absoluteAt a p) = a.1 ↔ p.1 = 0 := by
    rw [absolute_recover _ _ hq, add_eq_right]
  simp only [e'] at e
  let g := fun p : F × F => if p.1 = 0 then (1:ℤ) else 0
  have hg (p : F × F) : g p * g p = g p := by unfold g; split <;> simp
  have hs : (∑ p, g p) = (Fintype.card F : ℤ) := by
    rw [Fintype.sum_prod_type, sum_comm]
    change (∑ _y : F, ∑ x : F, if x = 0 then (1:ℤ) else 0) = _
    simp
  change (Fintype.card (F × F) : ℤ) * (∑ p, g p * g p) = (∑ p, g p) * ∑ p, g p at e
  simp only [hg, hs, Fintype.card_prod, Nat.cast_mul] at e
  have hq' : (9:ℤ) ≤ Fintype.card F := by exact_mod_cast hq
  have hz : (Fintype.card F : ℤ)^2 * ((Fintype.card F : ℤ)-1) = 0 := by
    linear_combination e
  exact (mul_ne_zero (by positivity) (by omega)) hz

#print axioms quadratic_sum
#print axioms slice_character
#print axioms correction_square
#print axioms slice_pos
#print axioms slice_support
#print axioms eligible_card
#print axioms forced_zeros
#print axioms support_sum
#print axioms absolute_recover
#print axioms absolute_dependent
end
end FqtCov
