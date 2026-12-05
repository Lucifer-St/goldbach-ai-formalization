import ControlledLine
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

namespace LiLiuRank.ProperPowers
open Finset
open scoped BigOperators

noncomputable def proper (N : Nat) : Finset Nat := by
  classical exact (Icc 1 N).filter (fun n => IsPrimePow n ∧ ¬n.Prime)

theorem count (N : Nat) : (proper N).card ≤ N.sqrt * Nat.log 2 N := by
  classical
  let box := (Icc 1 N.sqrt).product (Icc 1 (Nat.log 2 N))
  have cover : proper N ⊆ box.image (fun p : Nat × Nat => p.1^p.2) := by
    intro n hn
    obtain ⟨bound,pp,np⟩:=mem_filter.mp hn
    obtain ⟨p,k,hp,hk,he⟩ := (isPrimePow_nat_iff n).mp pp
    have two : 2≤k := by
      by_contra! h
      have one : k=1 := by omega
      rw [one,pow_one] at he
      exact np (he ▸ hp)
    have lim:= (mem_Icc.mp bound).2
    have sq : p^2 ≤ N := (Nat.pow_le_pow_right hp.pos two).trans (he.symm ▸ lim)
    have exp : k ≤ Nat.log 2 N := Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le k).trans (he.symm ▸ lim))
    exact mem_image.mpr ⟨(p,k),mem_product.mpr ⟨mem_Icc.mpr ⟨hp.one_le,Nat.le_sqrt'.2 sq⟩,
      mem_Icc.mpr ⟨hk,exp⟩⟩,he⟩
  apply (card_le_card cover).trans
  apply card_image_le.trans
  simp [box,Nat.card_Icc]

noncomputable def either (N : Nat) := (proper N) ∪ (proper N).image (fun m => N-m)

theorem either_count (N : Nat) : (either N).card ≤ 2*(N.sqrt*Nat.log 2 N) := by
  have u := Finset.card_union_le (proper N) ((proper N).image (fun m => N-m))
  have v := card_image_le (f:=fun m => N-m) (s:=proper N)
  have c := count N
  change ((proper N) ∪ (proper N).image (fun m => N-m)).card ≤ _
  omega

private theorem nonprime_zero {N n : Nat} (bound : n ∈ Icc 1 N) (off : n∉proper N) :
    ArithmeticFunction.vonMangoldt n = ControlledLine.primeWeight n := by
  by_cases pr : n.Prime
  · simp [ControlledLine.primeWeight,pr,ArithmeticFunction.vonMangoldt_apply_prime pr]
  · have h : ¬IsPrimePow n := fun h => off (mem_filter.mpr ⟨bound,h,pr⟩)
    simp [ControlledLine.primeWeight,pr,ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h]

/-- This bound is uniform over all nonnegative weights bounded by K. -/
theorem weighted_excess (N : Nat) (hN : 1≤N) (S : Finset Nat) (subl : S⊆Ico 1 N)
    (w : Nat → ℝ) (K : ℝ) (hK : 0≤K) (w0 : ∀ n∈S, 0≤w n) (wK : ∀ n∈S,w n≤K) :
    (∑ n ∈ S, w n * (ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n) -
      ControlledLine.primeWeight n*ControlledLine.primeWeight (N-n))) ≤
      ((2*(N.sqrt*Nat.log 2 N):Nat):ℝ)*K*(Real.log N)^2 := by
  classical
  let P := either N
  have L0 := Real.log_nonneg (by exact_mod_cast hN : (1:ℝ) ≤ N)
  have each (n : Nat) (hn : n∈S) :
      w n * (ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n) -
        ControlledLine.primeWeight n*ControlledLine.primeWeight (N-n)) ≤
      (if n∈P then K*(Real.log N)^2 else 0) := by
    obtain ⟨one,top⟩:=mem_Ico.mp (subl hn)
    have bounds1 : n∈Icc 1 N := mem_Icc.mpr ⟨one,top.le⟩
    have bounds2 : N-n∈Icc 1 N := mem_Icc.mpr ⟨by omega,Nat.sub_le ..⟩
    by_cases hit : n∈P
    · rw [ite_eq_left hit]
      have z (m : Nat) (hm : m∈Icc 1 N) : ArithmeticFunction.vonMangoldt m ≤ Real.log N :=
        ArithmeticFunction.vonMangoldt_le_log.trans (Real.log_le_log (by exact_mod_cast (show 0<m by have := (mem_Icc.mp hm).1; omega))
          (by exact_mod_cast (mem_Icc.mp hm).2))
      have p (m : Nat) : 0≤ControlledLine.primeWeight m := by
        unfold ControlledLine.primeWeight
        split
        next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
        next => exact le_rfl
      have upper := mul_le_mul (z n bounds1) (z (N-n) bounds2) ArithmeticFunction.vonMangoldt_nonneg L0
      have loss := sub_le_self (ArithmeticFunction.vonMangoldt n*ArithmeticFunction.vonMangoldt (N-n))
        (mul_nonneg (p n) (p (N-n)))
      calc _ ≤ w n*(Real.log N)^2 := mul_le_mul_of_nonneg_left (by nlinarith only [upper,loss] : _ ≤ _) (w0 n hn)
           _ ≤ _ := mul_le_mul_of_nonneg_right (wK n hn) (sq_nonneg _)
    · rw [ite_eq_right hit]
      have a : n∉proper N := fun h => hit (mem_union_left _ h)
      have b : N-n∉proper N := fun h => hit (mem_union_right _ (mem_image.mpr ⟨N-n,h,by omega⟩))
      simp [nonprime_zero bounds1 a,nonprime_zero bounds2 b]
  have total := Finset.sum_le_sum each
  rw [←Finset.sum_filter,sum_const,nsmul_eq_mul] at total
  have sub : S.filter (fun n => n ∈ P) ⊆ P := fun _ h => (mem_filter.mp h).2
  have num : ((S.filter (fun n => n∈P)).card:ℝ) ≤ ((2*(N.sqrt*Nat.log 2 N):Nat):ℝ) := by
    exact_mod_cast (card_le_card sub).trans (either_count N)
  exact total.trans (by simpa [mul_assoc] using mul_le_mul_of_nonneg_right num (mul_nonneg hK (sq_nonneg (Real.log N))))

end LiLiuRank.ProperPowers
