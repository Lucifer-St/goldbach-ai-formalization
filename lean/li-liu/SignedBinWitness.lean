import SignedBinFacts
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LiLiuRank.SignedBinFacts
open Finset

noncomputable def sigma (N : Nat) : ℝ :=
  2*(∏' p : Nat, twin p)* ∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2))
noncomputable def count (N : Nat) := max 1 ⌊(Real.log N)^2⌋₊
noncomputable def width (l : Nat) : ℝ := 1/(16*(l:ℝ))
noncomputable def bump (l : Nat) (i : Fin (2*l)) (u : ℝ) :=
  let w := width l
  let a := 3/8 + (i.val:ℝ)*w
  (rho ((u-a)/w)+rho ((1-u-a)/w))/Real.sqrt (2*w*A)
noncomputable def binMass (N l : Nat) (i : Fin (2*l)) : ℝ :=
  (∑ m ∈ (Ico 1 N).filter (fun m : Nat => m.Coprime N),
    ArithmeticFunction.vonMangoldt m*ArithmeticFunction.vonMangoldt (N-m)*(bump l i ((m:ℝ)/N))^2)/N

theorem count_example : count 32768 = 108 := by
  have lg : Real.log (32768:ℝ)=15*Real.log 2 := by
    rw [show (32768:ℝ)=2^15 by norm_num, Real.log_pow]; norm_num
  have lo : (10.397:ℝ)≤Real.log 32768 := by linarith [Real.log_two_gt_d9]
  have hi : Real.log 32768≤(10.398:ℝ) := by linarith [Real.log_two_lt_d9]
  have floor : ⌊(Real.log (32768:ℝ))^2⌋₊ = 108 := by
    apply (Nat.floor_eq_iff (sq_nonneg _)).2
    constructor
    · exact (by norm_num : ((108:Nat):ℝ)≤(10.397:ℝ)^2).trans (pow_le_pow_left₀ (by norm_num) lo 2)
    · exact (pow_le_pow_left₀ (by linarith) hi 2).trans_lt (by norm_num)
  simp [count,floor]

private theorem rho_square : (49/50:ℝ)*Real.exp (-8) ≤ rho (253/512)^2 := by
  rw [rho,ite_eq_left (by norm_num),←Real.exp_nat_mul]
  have lag : (-8:ℝ) + (-1/50) ≤ ((2:Nat):ℝ)*(-(1/((253/512)*(1-253/512)))) := by norm_num
  have e := Real.exp_le_exp.mpr lag
  rw [Real.exp_add] at e
  have price : (49/50:ℝ)≤Real.exp (-1/50) := by linarith [Real.add_one_le_exp (-1/50)]
  exact (mul_le_mul_of_nonneg_right price (Real.exp_pos _).le).trans (by simpa only [mul_comm] using e)

private abbrev idx : Fin (2*108) := ⟨172,by decide⟩

theorem bump_square : 820 ≤ (bump 108 idx ((15559:ℝ)/32768))^2 := by
  have off : rho (44803/512)=0 := by rw [rho,ite_eq_right (by norm_num)]
  have val : bump 108 idx ((15559:ℝ)/32768)=rho (253/512)/Real.sqrt (A/864) := by
    unfold bump width
    norm_num only [idx,Nat.cast_ofNat]
    rw [off,add_zero,show 1/864*A=A/864 by ring]
  rw [val,div_pow,Real.sq_sqrt (by linarith [mass_bounds.1] : 0≤A/864)]
  apply (le_div_iff₀ (by linarith [mass_bounds.1] : 0<A/864)).2
  linarith [rho_square,mass_bounds.2,Real.exp_pos (-8)]

private theorem prime_log {p : Nat} (large : 8192≤p) : (9:ℝ)≤Real.log p := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<2^13) (show (2:ℝ)^13≤p by exact_mod_cast large)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem actual_bin : 7*sigma 32768/8 ≤ binMass 32768 108 idx := by
  have fac : (32768:Nat).primeFactors={2} := by decide +kernel
  have sig : sigma 32768≤2 := by
    have empty : (({2}:Finset Nat).filter (2 < ·)) = ∅ := by decide
    unfold sigma; rw [fac,empty,prod_empty,mul_one]
    linarith [twin_upper]
  let weight := fun m : Nat => ArithmeticFunction.vonMangoldt m *
    ArithmeticFunction.vonMangoldt (32768-m)*(bump 108 idx ((m:ℝ)/32768))^2
  let S := (Ico 1 32768).filter (fun m : Nat => m.Coprime 32768)
  have mem : 15559∈S := by
    apply mem_filter.mpr
    exact ⟨mem_Ico.mpr ⟨by decide,by decide⟩,by decide⟩
  have one := single_le_sum (f:=weight) (fun i (_ : i∈S) => by
    dsimp [weight]; exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg) (sq_nonneg _)) mem
  have pair : (81:ℝ) ≤ ArithmeticFunction.vonMangoldt 15559*ArithmeticFunction.vonMangoldt (32768-15559) := by
    rw [show (32768-15559:Nat)=17209 by decide,ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 15559),
      ArithmeticFunction.vonMangoldt_apply_prime (by norm_num : Nat.Prime 17209)]
    rw [show (81:ℝ)=9*9 by norm_num]
    exact mul_le_mul (prime_log (p:=15559) (by decide)) (prime_log (p:=17209) (by decide)) (by norm_num) (by linarith [prime_log (p:=15559) (by decide)])
  have enough : (81:ℝ)*820 ≤ weight 15559 :=
    mul_le_mul pair bump_square (by norm_num) (by linarith)
  change _ ≤ (∑ m ∈ S, weight m)/32768
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<32768)).2
  linarith

theorem at_frozen_count : ∃ i : Fin (2*count 32768), 7*sigma 32768/8 ≤ binMass 32768 (count 32768) i := by
  rw [count_example]
  exact ⟨idx,actual_bin⟩

#print axioms at_frozen_count
end LiLiuRank.SignedBinFacts
