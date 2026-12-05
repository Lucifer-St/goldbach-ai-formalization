import FrozenCenter
import ProperPowerBudget
import UniformConstants
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace SignedDensity
open Finset ArithmeticFunction LiLiuRank LiLiuRank.SignedBinFacts Filter
open scoped Topology BigOperators

noncomputable def centralPairs (N l : Nat) (i : Fin (2*l)) :=
  ((Ico 1 N).filter (fun m : Nat=>m.Coprime N)).filter
    (fun m=>m.Prime ∧ (N-m).Prime ∧ bump l i ((m:ℝ)/N)≠0)

theorem bin_pair_count {N l : Nat} (np : 0<N) (lp : 0<l) (i : Fin (2*l)) :
    (N:ℝ)*binMass N l i≤(((centralPairs N l i).card:ℝ)+((2*(N.sqrt*Nat.log 2 N):Nat):ℝ))*
      (8*(l:ℝ)*Real.exp (-8)/A)*(Real.log N)^2 := by
  let S:=(Ico 1 N).filter (fun m : Nat=>m.Coprime N)
  let w:=fun m : Nat=>(bump l i ((m:ℝ)/N))^2
  let P:=ControlledLine.primeWeight
  let B:=8*(l:ℝ)*Real.exp (-8)/A
  have Ap:=mass_bounds.1
  have b0 : 0≤B := by dsimp [B]; positivity
  have sub : S⊆Ico 1 N := filter_subset ..
  have excess:=ProperPowers.weighted_excess N np S sub w B b0 (fun _ _=>sq_nonneg _) (fun m _=>peak_sq lp i _)
  let trueTerm := fun m:Nat=>w m*(P m*P (N-m))
  have nonzero (m : Nat) (_ : m∈S) (nz : trueTerm m≠0) :
      m.Prime ∧ (N-m).Prime ∧ bump l i ((m:ℝ)/N)≠0 := by
    by_contra h
    by_cases p : m.Prime
    · by_cases q : (N-m).Prime
      · have z : bump l i ((m:ℝ)/N)=0 := by by_contra b; exact h ⟨p,q,b⟩
        exact nz (by simp [trueTerm,w,z])
      · exact nz (by simp [trueTerm,P,ControlledLine.primeWeight,q])
    · exact nz (by simp [trueTerm,P,ControlledLine.primeWeight,p])
  have lim (m : Nat) (hm : m∈centralPairs N l i) : trueTerm m≤B*(Real.log N)^2 := by
    obtain ⟨ins,p,q,_⟩:=mem_filter.mp hm
    obtain ⟨one,less⟩:=mem_Ico.mp (mem_filter.mp ins).1
    have ll : Real.log m≤Real.log N := Real.log_le_log (Nat.cast_pos.mpr p.pos) (by exact_mod_cast less.le)
    have lr : Real.log ((N-m:Nat):ℝ)≤Real.log N := Real.log_le_log (Nat.cast_pos.mpr q.pos) (Nat.cast_le.mpr (Nat.sub_le N m))
    have pro := mul_le_mul ll lr (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    rw [←sq] at pro
    change w m*(P m*P (N-m))≤_
    simp only [P,ControlledLine.primeWeight,ite_eq_left p,ite_eq_left q]
    exact mul_le_mul (peak_sq lp i _) pro
      (mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)) b0
  have trueSum : (∑ m∈S,trueTerm m)≤((centralPairs N l i).card:ℝ)*B*(Real.log N)^2 := by
    have eq := Finset.sum_filter_of_ne nonzero
    change (∑ m∈centralPairs N l i,trueTerm m)=_ at eq
    rw [←eq]
    simpa only [sum_const,nsmul_eq_mul,mul_assoc] using (sum_le_sum lim)
  have arr : (N:ℝ)*binMass N l i-(∑ m∈S,trueTerm m) =
      ∑ m∈S,w m*(vonMangoldt m*vonMangoldt (N-m)-P m*P (N-m)) := by
    unfold binMass
    rw [mul_comm (N:ℝ) (_ / _),div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr np.ne')]
    change (∑ m∈S,_)-(∑ m∈S,_) = _
    rw [←sum_sub_distrib]
    apply sum_congr rfl
    intro m _
    change _*w m-w m*_ = _
    ring
  rw [←arr] at excess
  change _≤_*B*_
  linarith only [excess,trueSum]

private theorem power_cost_small : ∀ᶠ N : Nat in atTop,
    ((2*(N.sqrt*Nat.log 2 N):Nat):ℝ)*(8*(count N:ℝ)*Real.exp (-8)/A)*(Real.log N)^2 < (N:ℝ)/2 := by
  have Ap:=mass_bounds.1
  have L2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let K:=16*Real.exp (-8)/(A*Real.log 2)
  have kpos : 0<K := by dsimp [K]; positivity
  have decay := (isLittleO_log_rpow_rpow_atTop 5 (show (0:ℝ)<1/2 by norm_num)).bound
      (show 0 < 1/(4*K) by positivity)
  have hnat:=tendsto_natCast_atTop_atTop.eventually decay
  filter_upwards [hnat,eventually_ge_atTop (4:Nat)] with N decay n4
  have nr : (4:ℝ)≤N := by exact_mod_cast n4
  have npos : (0:ℝ)<N := by linarith
  have ll : 1≤Real.log (N:ℝ) := (Real.le_log_iff_exp_le npos).mpr (by linarith [Real.exp_one_lt_d9])
  have cnt : (count N:ℝ)≤(Real.log N)^2 := by
    unfold count
    rw [Nat.cast_max]
    apply max_le _ (Nat.floor_le (sq_nonneg _))
    simp only [Nat.cast_one]; nlinarith only [one_le_pow₀ ll (n:=2)]
  have nl : (Nat.log 2 N:ℝ)≤Real.log N/Real.log 2 := by simpa only [Real.logb, Nat.cast_ofNat] using Real.natLog_le_logb N 2
  have sqr := Real.nat_sqrt_le_real_sqrt (a:=N)
  have correct : 0≤Real.log (N:ℝ) := ll.trans' zero_le_one
  have dd : (Real.log N)^5≤ (1/(4*K))*Real.sqrt N := by
    simpa only [Function.comp_apply, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg correct _),
      abs_of_nonneg (Real.rpow_nonneg npos.le _), Real.rpow_ofNat,abs_of_nonneg (pow_nonneg correct 5),←Real.sqrt_eq_rpow,abs_of_nonneg (Real.sqrt_nonneg _)] using decay
  have power := mul_le_mul sqr nl (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  have step := mul_le_mul power cnt (Nat.cast_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (div_nonneg correct L2.le))
  have mult := mul_le_mul_of_nonneg_right step (show 0≤16*Real.exp (-8)/A*(Real.log N)^2 by positivity)
  have cost : ((2*(N.sqrt*Nat.log 2 N):Nat):ℝ)*(8*(count N:ℝ)*Real.exp (-8)/A)*(Real.log N)^2≤ K*Real.sqrt N*(Real.log N)^5 := by
    push_cast
    dsimp [K]
    convert mult using 1 <;> ring
  apply cost.trans_lt
  have r:=mul_le_mul_of_nonneg_left dd (mul_nonneg kpos.le (Real.sqrt_nonneg N))
  calc _ ≤ _ := r
       _ = (N:ℝ)/4 := by field_simp; nlinarith only [Real.sq_sqrt npos.le]
       _ < _ := by linarith

/-- An arithmetic consequence valid at every sufficiently large qualifying modulus. -/
theorem good_mass_gives_distinct_central_primes : ∀ᶠ N : Nat in atTop,
    (∃ i : Fin (2*count N),SignedBinFacts.sigma N/2≤binMass N (count N) i) →
    ∃ p q : Nat,p.Prime ∧ q.Prime ∧ p+q=N ∧ p≠q ∧
      3*(N:ℝ)/8<p ∧ (p:ℝ)<5*(N:ℝ)/8 ∧ 3*(N:ℝ)/8<q ∧ (q:ℝ)<5*(N:ℝ)/8 := by
  filter_upwards [power_cost_small,eventually_ge_atTop (1:Nat)] with N small np
  rintro ⟨i,h⟩
  have lp : 0<count N := (show 1≤count N from le_max_left ..)
  have nr : (0:ℝ)<N := Nat.cast_pos.mpr np
  have budget:=bin_pair_count np lp i
  have nonempty : (centralPairs N (count N) i).Nonempty := by
    by_contra empty
    rw [Finset.not_nonempty_iff_eq_empty.mp empty,card_empty,Nat.cast_zero,zero_add] at budget
    nlinarith only [budget,small, mul_le_mul_of_nonneg_left h nr.le, mul_le_mul_of_nonneg_left (sigma_lower N) nr.le]
  obtain ⟨p,hp⟩:=nonempty
  obtain ⟨ins,pr,qr,active⟩:=mem_filter.mp hp
  have pN:= (mem_Ico.mp (mem_filter.mp ins).1).2.le
  obtain ⟨low,high,mid⟩:=bump_support lp i active
  have left:= (lt_div_iff₀ nr).mp low
  have right:= (div_lt_iff₀ nr).mp high
  have qr' : ((N-p:Nat):ℝ)=(N:ℝ)-p := Nat.cast_sub pN
  refine ⟨p,N-p,pr,qr,by omega,?_,by linarith,by linarith,by linarith,by linarith⟩
  intro eq
  apply mid
  apply (div_eq_iff nr.ne').2
  have eq' : (p:ℝ)=((N-p:Nat):ℝ) := by exact_mod_cast eq
  linarith

#print axioms good_mass_gives_distinct_central_primes
end SignedDensity
