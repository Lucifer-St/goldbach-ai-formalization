import SignedBinWitness
import AnalyticBumpBudget

namespace LiLiuRank.SignedBinFacts
open Finset Filter

private noncomputable def fullFactor (n : Nat) : ℝ :=
  if 2<n then 1-1/((n:ℝ)-1)^2 else 1

private theorem product_all (n : Nat) :
    (∏ p ∈ range (n+3), fullFactor p) = ((n:ℝ)+2)/(2*((n:ℝ)+1)) := by
  induction n with
  | zero => norm_num [Finset.prod_range_succ,fullFactor]
  | succ n ih =>
    rw [show n+1+3=(n+3)+1 by omega,prod_range_succ,ih,fullFactor,ite_eq_left (by omega)]
    push_cast
    rw [show (n:ℝ)+3-1=(n:ℝ)+2 by ring,show (n:ℝ)+1+1=(n:ℝ)+2 by ring]
    have d1 : (n:ℝ)+1≠0 := by positivity
    have d2 : (n:ℝ)+2≠0 := by positivity
    field_simp [d1,d2] <;> ring

private theorem factor_nonneg (n : Nat) : 0≤fullFactor n := by
  unfold fullFactor
  split
  next h =>
    have nr : 2<(n:ℝ) := by exact_mod_cast h
    have den : 1≤((n:ℝ)-1)^2 := by nlinarith [sq_nonneg ((n:ℝ)-2)]
    linarith [(one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) den)]
  next => norm_num

private theorem product_floor (n : Nat) : (1/2:ℝ) ≤ ∏ p ∈ range (n+3), twin p := by
  have sub (p : Nat) : fullFactor p ≤ twin p := by
    by_cases h : 2<p
    · by_cases hp : p.Prime <;> simp [fullFactor,twin,h,hp] <;> positivity
    · simp [fullFactor,twin,h]
  have le := Finset.prod_le_prod₀ (s:=range (n+3)) (fun i _ => factor_nonneg i) (fun i _ => sub i)
  rw [product_all] at le
  exact le_trans ((le_div_iff₀ (by positivity : 0<2*((n:ℝ)+1))).2 (by linarith)) le

theorem twin_lower : (1/2:ℝ) ≤ ∏' n, twin n := by
  apply ge_of_tendsto twin_product.hasProd.tendsto_prod_nat
  filter_upwards [eventually_ge_atTop (3:Nat)] with n hn
  simpa [Nat.sub_add_cancel hn] using product_floor (n-3)

theorem sigma_lower (N : Nat) : 1≤sigma N := by
  have fac : 1 ≤ ∏ p ∈ N.primeFactors.filter (2 < ·), (((p:ℝ)-1)/((p:ℝ)-2)) := by
    apply Finset.one_le_prod₀
    intro p hp
    have h : 2<(p:ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
    apply (le_div_iff₀ (by linarith : 0<(p:ℝ)-2)).2
    linarith
  change 1≤(2*(∏' n, twin n))*_
  exact one_le_mul_of_one_le_of_one_le (by linarith [twin_lower]) fac

theorem true_prime_line_uniform {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : Nat) (n0 : 0<N) (k : ℝ) (hk : 1≤k) (mask : Nat → ℝ)
    (hm : ∀ m∈ControlledLine.central N, mask m∈Set.Icc (0:ℝ) 1) (h : Nat → H)
    (atom : ∀ n : Nat, 1≤n → ‖h n‖^2 ≤ 2*Real.pi)
    (small : ControlledLine.massAt N ≤ A*sigma N/(32*k)) :
    ‖ControlledLine.sumAtoms (ControlledLine.central N) (ControlledLine.coefficient N mask)
      h (fun m => h (N-m))‖ < (sigma N/(4*Real.sqrt (U k)))/8 :=
  analytic_line_eighth hk (lt_of_lt_of_le zero_lt_one (sigma_lower N))
    ((ControlledLine.reflected_prime_norm N n0 mask hm h atom).trans
      (mul_le_mul_of_nonneg_left small (by positivity)))

#print axioms true_prime_line_uniform
end LiLiuRank.SignedBinFacts
