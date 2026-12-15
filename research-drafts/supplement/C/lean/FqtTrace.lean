import FqtCovariance
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Change of normalization from the integer-valued ternary trace to the
complex additive character. The r ↔ trace identity is adapted from the
existing verified Char3Slices.r_eq (private), blob 619f1f1397a2b234f6b7a6d27edadeab31e5bf9b. -/
namespace FqtCov
open Finset
noncomputable section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 3]

local instance : Algebra (ZMod 3) F := ZMod.algebra _ _

def tr (z : F) : ZMod 3 := Algebra.trace (ZMod 3) F z
def char3 (F : Type) [Field F] [Fintype F] [CharP F 3] : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod 3) F).toAddMonoidHom
def ternary (z : F) : ℤ :=
  if ∑ j ∈ range (Nat.log 3 (Fintype.card F)), z^((3:ℕ)^j) = 0 then 2 else -1

omit [DecidableEq F] in
theorem char3_ne_one : char3 F ≠ 1 := by
  obtain ⟨x,hx⟩ := Algebra.trace_surjective (K:=ZMod 3) (L:=F) 1
  refine AddChar.ne_one_iff.mpr ⟨x, ?_⟩
  change ZMod.stdAddChar (Algebra.trace (ZMod 3) F x) ≠ 1
  rw [hx, ← (ZMod.stdAddChar (N:=3)).map_zero_eq_one]
  exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)

theorem ternary_formula (z : F) : ternary z = if tr z = 0 then 2 else -1 := by
  have hd : Fintype.card F = 3 ^ Module.finrank (ZMod 3) F := by
    simpa using (Module.card_eq_pow_finrank (K := ZMod 3) (V := F))
  have hh := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) F z
  simp only [Nat.card_eq_fintype_card, ZMod.card] at hh
  rw [ternary, hd, Nat.log_pow (by decide), ← hh]
  simp [tr]
  split_ifs <;> simp_all

theorem ternary_char (z : F) : (ternary z : ℂ) = char3 F z + char3 F (-z) := by
  let e : AddChar (ZMod 3) ℂ := ZMod.stdAddChar
  have he : e ≠ 1 :=
    AddChar.ne_one_iff.mpr ⟨1, by
      rw [← e.map_zero_eq_one]
      exact fun h => one_ne_zero (ZMod.injective_stdAddChar h)⟩
  have hs := AddChar.sum_eq_zero_of_ne_one he
  have heq : (univ : Finset (ZMod 3)) = {0, 1, -1} := by decide
  rw [heq, sum_insert (by decide), sum_insert (by decide), sum_singleton, e.map_zero_eq_one] at hs
  rw [ternary_formula]
  change ((if tr z = 0 then 2 else -1 : ℤ) : ℂ) = e (tr z) + e (tr (-z))
  rw [show tr (-z) = -tr z by simp [tr]]
  have hc : tr z ∈ ({0, 1, -1} : Finset (ZMod 3)) := heq ▸ mem_univ _
  simp only [mem_insert, mem_singleton] at hc
  rcases hc with hc|hc|hc
  · norm_num [hc]
  · rw [hc, ite_eq_right one_ne_zero]
    push_cast
    linear_combination -hs
  · rw [hc, ite_eq_right (neg_ne_zero.mpr one_ne_zero), neg_neg]
    push_cast
    linear_combination -hs

theorem sum_K (b : F) :
    ((∑ u ∈ (univ : Finset F).erase 0, ternary (u+b/u) : ℤ) : ℂ) =
    2 * K (char3 F) b := by
  let S := (univ : Finset F).erase 0
  let ψ := char3 F
  have pos : (∑ u ∈ S, ψ (u+b/u)) = K ψ b := by
    unfold K
    refine sum_bij' (fun u _ => u⁻¹) (fun x _ => x⁻¹) ?_ ?_ ?_ ?_ ?_
    · intro u hu; exact mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp hu).1, mem_univ _⟩
    · intro x hx; exact mem_erase.mpr ⟨inv_ne_zero (mem_erase.mp hx).1, mem_univ _⟩
    · intro u _; exact inv_inv u
    · intro x _; exact inv_inv x
    · intro u _; simp [div_eq_mul_inv]
  have neg : (∑ u ∈ S, ψ (-(u+b/u))) = ∑ u ∈ S, ψ (u+b/u) := by
    refine sum_bij' (fun u _ => -u) (fun x _ => -x) ?_ ?_ ?_ ?_ ?_
    · intro u hu; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hu).1, mem_univ _⟩
    · intro x hx; exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1, mem_univ _⟩
    · intro u _; exact neg_neg u
    · intro x _; exact neg_neg x
    · intro u _; simp [add_comm, div_neg]
  simp only [Int.cast_sum, ternary_char, sum_add_distrib]
  exact (congrArg₂ (· + ·) pos (neg.trans pos)).trans (two_mul _).symm

theorem sum_H (b : F) :
    ((∑ y ∈ (univ : Finset F).filter (fun y => y^2 = b), ternary y : ℤ) : ℂ) =
    2 * H (char3 F) b := by
  have neg : (∑ y : F, if y^2 = b then char3 F (-y) else 0) = H (char3 F) b := by
    unfold H
    rw [← Equiv.sum_comp (Equiv.neg F) (fun y : F => if y^2 = b then char3 F y else 0)]
    simp
  simp only [Int.cast_sum, ternary_char, sum_add_distrib]
  rw [sum_filter, sum_filter, neg, two_mul]
  rfl

#print axioms char3_ne_one
#print axioms ternary_char
#print axioms sum_K
#print axioms sum_H
end
end FqtCov
