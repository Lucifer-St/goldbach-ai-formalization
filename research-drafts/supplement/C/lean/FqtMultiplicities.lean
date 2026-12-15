import FqtSupport

/-! Multiplicities as an identity of integer test functions on six times
the slice size. Choosing an indicator includes coincident rows automatically.
Forced zero labels outside the eligible set are counted separately. -/
namespace FqtCov
open Finset Char3Count
open scoped Classical
noncomputable section
variable {F : Type} [Field F] [Fintype F] [CharP F 3]

def k2 (b : F) : ℤ := ∑ a ∈ univ.erase (0:F), ternary (a+b/a)
def h2 (b : F) : ℤ := ∑ a ∈ univ.filter (fun a => a^2=b), ternary a
theorem k2_eq (b : F) : (k2 b : ℂ) = 2*K (char3 F) b := sum_K b
theorem h2_eq (b : F) : (h2 b : ℂ) = 2*H (char3 F) b := sum_H b

def row (c d a : F) := ternary (a+parameter c d/a)

theorem row_cases (c d a : F) : row c d a = 2 ∨ row c d a = -1 := by
  unfold row ternary
  split <;> simp

theorem row_sum (c d : F) :
    (∑ a ∈ univ.erase (0:F), row c d a) = k2 (parameter c d) := rfl

theorem correction_sum (c d : F) :
    (∑ a ∈ univ.erase (0:F), correction c d a) =
      (Fintype.card F : ℤ) * h2 (parameter c d) := by
  refine Eq.trans ?_ (Char3Slices.double_sum Char3Slices.r Char3Slices.sum_r (parameter c d))
  refine sum_congr rfl fun a ha => ?_
  unfold correction
  rw [slice_trace c d a (mem_erase.mp ha).1,
    show ternary (a+parameter c d/a) = Char3Slices.r (a+parameter c d/a) by rfl]
  ring

def weighted (c d : F) (f : ℤ → ℤ) : ℤ :=
  ∑ u ∈ eligible c, f (6*sliceSize c d u)

theorem weighted_double (c d : F) (f : ℤ → ℤ) :
    (∑ a ∈ univ.erase (0:F), f (6*sliceSize c d (c+a^2))) = 2 * weighted c d f := by
  simpa only [weighted, two_nsmul, sum_add_distrib, two_mul] using
    double_eligible c (fun u => f (6*sliceSize c d u))

theorem odd_local (q r t y : ℤ) (f : ℤ → ℤ) (hr : r=2 ∨ r= -1)
    (ht : t^2 = q*(-1*(r^2-2)+2)) (hy : y^2=3*q) :
    6*y*f (2*(q-1)+r+t) =
    2*y*(r+1)*f (2*q) + (y*(2-r)+3*t)*f (2*q-3+y) + (y*(2-r)-3*t)*f (2*q-3-y) := by
  rcases hr with h|h <;> subst r
  · have h0 : t=0 := by nlinarith
    rw [h0, show 2*(q-1)+2+0=2*q by ring]
    ring
  · have he : t^2=y^2 := by linear_combination ht - hy
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · rw [h, show 2*(q-1)+ -1+y=2*q-3+y by ring]
      ring
    · rw [h, show 2*(q-1)+ -1+ -y=2*q-3-y by ring]
      ring

theorem odd_table (c d : F) (f : ℤ → ℤ) (he : quadraticChar F (-1) = -1)
    (y : ℤ) (hy : y^2 = 3*(Fintype.card F : ℤ)) :
    12 * weighted c d f =
    let q := (Fintype.card F : ℤ)
    let k := k2 (parameter c d)
    let h := h2 (parameter c d)
    2*(q-1+k)*f (2*q) + (2*(q-1)-k+y*h)*f (2*q-3+y) +
      (2*(q-1)-k-y*h)*f (2*q-3-y) := by
  let q := (Fintype.card F : ℤ)
  have e (a : F) (ha : a ∈ univ.erase (0:F)) :
      6*y*f (6*sliceSize c d (c+a^2)) =
      2*y*(row c d a+1)*f (2*q) +
      (y*(2-row c d a)+3*correction c d a)*f (2*q-3+y) +
      (y*(2-row c d a)-3*correction c d a)*f (2*q-3-y) := by
    have ht := correction_square c d a (mem_erase.mp ha).1
    rw [he] at ht
    have h := odd_local q _ _ y f (row_cases c d a) ht hy
    rw [show 2*(q-1)+row c d a + correction c d a = 6*sliceSize c d (c+a^2)
        by unfold correction row q; ring] at h
    exact h
  have h := sum_congr rfl e
  have hc : ((univ.erase (0:F)).card : ℤ) = (Fintype.card F : ℤ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, row_sum, correction_sum,
    weighted_double, sum_const, nsmul_eq_mul, hc] at h
  have hn : y ≠ 0 := by
    intro hz
    rw [hz] at hy
    have hp : 0 < (Fintype.card F : ℤ) := by positivity
    nlinarith
  apply mul_left_cancel₀ hn
  dsimp only [q] at h ⊢
  linear_combination h + h2 (parameter c d) * (f (2*(Fintype.card F : ℤ)-3-y) -
    f (2*(Fintype.card F : ℤ)-3+y)) * hy

/-- Twice the signed square root Y, written without complex numbers. -/
def twiceY (c d a : F) : ℤ :=
  if row c d a=2 then correction c d a else -2*correction c d a

theorem twiceY_eq (c d a : F) (ha : a ≠ 0) (he : quadraticChar F (-1) = 1) :
    (twiceY c d a : ℂ) = 2 * (chi F a * G F) := by
  have e : (correction c d a : ℂ) = chi F a * G F * (row c d a : ℂ) := by
    rw [slice_character _ _ _ ha, wave, row, ternary_char, chi_cast (-1:F), he,
      Int.cast_one, one_mul]
  unfold twiceY
  rcases row_cases c d a with hr|hr <;> rw [hr] at e <;>
    norm_num [hr, e]
  ring

theorem twiceY_sum (c d : F) (he : quadraticChar F (-1) = 1) :
    (∑ a ∈ univ.erase (0:F), twiceY c d a) = 0 := by
  have hχ : (∑ a ∈ univ.erase (0:F), chi F a) = 0 := by
    have h := sum_erase_add univ (chi F) (mem_univ (0:F))
    have hF : ringChar F ≠ 2 := by rw [ringChar.eq F 3]; decide
    simpa only [chi_cast, ← Int.cast_sum, quadraticChar_sum_zero hF, quadraticChar_zero,
      Int.cast_zero, add_zero] using h
  apply Int.cast_injective (α:=ℂ)
  rw [Int.cast_sum, sum_congr rfl (fun a ha => twiceY_eq c d a (mem_erase.mp ha).1 he),
    ← mul_sum, ← sum_mul, hχ, zero_mul, mul_zero, Int.cast_zero]

theorem even_local (q r t y : ℤ) (f : ℤ → ℤ) (hr : r=2 ∨ r= -1)
    (ht : t^2 = q*(1*(r^2-2)+2)) (hy : y^2=q) :
    let z := if r=2 then t else -2*t
    12*y*f (2*(q-1)+r+t) =
      (2*y*(r+1)+z+2*t)*f (2*q+2*y) +
      (2*y*(r+1)-z-2*t)*f (2*q-2*y) +
      (2*y*(2-r)+2*z-2*t)*f (2*q-3-y) +
      (2*y*(2-r)-2*z+2*t)*f (2*q-3+y) := by
  rcases hr with h|h <;> subst r
  · have he : t^2=(2*y)^2 := by linear_combination ht - 4*hy
    simp only [ite_true]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · rw [h, show 2*(q-1)+2+2*y=2*q+2*y by ring]
      ring
    · rw [h, show 2*(q-1)+2+ -(2*y)=2*q-2*y by ring]
      ring
  · have he : t^2=y^2 := by linear_combination ht - hy
    simp only [ite_eq_right (show (-1:ℤ) ≠ 2 by decide)]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with h|h
    · rw [h, show 2*(q-1)+ -1+y=2*q-3+y by ring]
      ring
    · rw [h, show 2*(q-1)+ -1+ -y=2*q-3-y by ring]
      ring

theorem even_table (c d : F) (f : ℤ → ℤ) (he : quadraticChar F (-1) = 1)
    (y : ℤ) (hy : y^2 = (Fintype.card F : ℤ)) :
    12 * weighted c d f =
    let q := (Fintype.card F : ℤ)
    let k := k2 (parameter c d)
    let h := h2 (parameter c d)
    (q-1+k+y*h)*f (2*q+2*y) + (q-1+k-y*h)*f (2*q-2*y) +
    (2*(q-1)-k-y*h)*f (2*q-3-y) + (2*(q-1)-k+y*h)*f (2*q-3+y) := by
  let q := (Fintype.card F : ℤ)
  have e (a : F) (ha : a ∈ univ.erase (0:F)) :
      12*y*f (6*sliceSize c d (c+a^2)) =
      (2*y*(row c d a+1)+twiceY c d a+2*correction c d a)*f (2*q+2*y) +
      (2*y*(row c d a+1)-twiceY c d a-2*correction c d a)*f (2*q-2*y) +
      (2*y*(2-row c d a)+2*twiceY c d a-2*correction c d a)*f (2*q-3-y) +
      (2*y*(2-row c d a)-2*twiceY c d a+2*correction c d a)*f (2*q-3+y) := by
    have ht := correction_square c d a (mem_erase.mp ha).1
    rw [he] at ht
    have h := even_local q _ _ y f (row_cases c d a) ht hy
    rw [show 2*(q-1)+row c d a + correction c d a = 6*sliceSize c d (c+a^2)
        by unfold correction row q; ring] at h
    exact h
  have h := sum_congr rfl e
  have hc : ((univ.erase (0:F)).card : ℤ) = (Fintype.card F : ℤ)-1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Nat.cast_sub Fintype.card_pos,Nat.cast_one]
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, row_sum, correction_sum,
    weighted_double, twiceY_sum c d he, sum_const, nsmul_eq_mul, hc] at h
  have hn : y ≠ 0 := by
    intro hz
    rw [hz] at hy
    have hp : 0 < (Fintype.card F : ℤ) := by positivity
    nlinarith
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (2:ℤ) ≠ 0) hn)
  dsimp only [q] at h ⊢
  linear_combination h + 2*h2 (parameter c d) * (
    f (2*(Fintype.card F : ℤ)-2*y) - f (2*(Fintype.card F : ℤ)+2*y) +
    f (2*(Fintype.card F : ℤ)-3-y) - f (2*(Fintype.card F : ℤ)-3+y)) * hy


theorem character_degree (m : ℕ) (hm : Fintype.card F = 3^m) :
    quadraticChar F (-1) = (-1:ℤ)^m := by
  rw [quadraticChar_neg_one (by rw [ringChar.eq F 3]; decide),
    hm, Nat.cast_pow, map_pow,
    ZMod.χ₄_nat_three_mod_four (show 3%4=3 by decide)]

/-- All finite fields in the paper have the required integer square root. -/
theorem table_parameters :
    (quadraticChar F (-1) = -1 ∧ ∃ y : ℤ, y^2=3*(Fintype.card F : ℤ)) ∨
    (quadraticChar F (-1) = 1 ∧ ∃ y : ℤ, y^2=(Fintype.card F : ℤ)) := by
  obtain ⟨m, _, hm⟩ := FiniteField.card F 3
  rw [character_degree _ hm, hm, Nat.cast_pow, Nat.cast_ofNat]
  rcases Nat.even_or_odd (m:ℕ) with he|ho
  · right
    refine ⟨he.neg_one_pow, ?_⟩
    obtain ⟨k,hk⟩ := he
    exact ⟨3^k, by rw [hk, pow_add, sq]⟩
  · left
    refine ⟨ho.neg_one_pow, ?_⟩
    obtain ⟨k,hk⟩ := ho
    refine ⟨3*3^k, ?_⟩
    rw [hk, pow_add, mul_comm 2 k, pow_mul]
    ring

/-- Testing the spectrum at any scaled value, including zero. -/
theorem complete_table (c d : F) (f : ℤ → ℤ) :
    2 * ((spectrumOf (relative c d)).map (fun s => f (6*s))).sum =
      2 * weighted c d f + ((Fintype.card F : ℤ)+1)*f 0 := by
  rw [spectrumOf, Multiset.map_map]
  change 2*(∑ w : F, f (6 * sliceSize c d (c+w))) = _
  have hs : (∑ w : F, f (6 * sliceSize c d (c+w))) = ∑ u, f (6*sliceSize c d u) :=
    Equiv.sum_comp (Equiv.addLeft c) (fun u => f (6*sliceSize c d u))
  rw [hs]
  have e (u : F) (hu : u ∈ univ \ eligible c) : f (6*sliceSize c d u) = f 0 := by
    have he := mt (eligible_iff c u).mpr (mem_sdiff.mp hu).2
    rw [sliceSize_zero he, mul_zero]
  rw [← sum_sdiff (subset_univ (eligible c)), sum_congr rfl e, sum_const, nsmul_eq_mul]
  have h : 2*((univ \ eligible c).card : ℤ) = (Fintype.card F : ℤ) + 1 := by
    exact_mod_cast forced_zeros c
  unfold weighted
  linear_combination f 0*h

/-- Take f to detect one slice size. The two signed tables above
compute the last weighted sum even when entries coincide. -/
theorem multiplicity (c d : F) (j : ℤ) :
    2*((spectrumOf (relative c d)).count j : ℤ) =
      2*weighted c d (fun t => if t = 6*j then 1 else 0) +
      ((Fintype.card F : ℤ)+1)*(if 0 = 6*j then 1 else 0) := by
  have h := complete_table c d (fun t => if t = 6*j then 1 else 0)
  have hw (s : Multiset ℤ) :
      (s.map (fun x => if 6*x=6*j then (1:ℤ) else 0)).sum = (s.count j : ℤ) := by
    rw [Multiset.sum_map_eq_nsmul_single j]
    · simp
    · intro x hx _
      simp [hx]
  rw [hw] at h
  exact h

#print axioms multiplicity
#print axioms character_degree
#print axioms table_parameters
#print axioms complete_table
#print axioms k2_eq
#print axioms h2_eq
#print axioms correction_sum
#print axioms odd_table
#print axioms twiceY_sum
#print axioms even_table
end
end FqtCov
