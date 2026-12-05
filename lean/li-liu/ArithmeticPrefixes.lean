import ModelSingular
import Conjectures.Goldbach.FiniteFixedNonunitMangoldt
import Conjectures.Goldbach.GrhProgressionError

namespace SignedDensity
open Finset FrontierModel FrontierModel.ModelCount ArithmeticFunction
open scoped BigOperators

noncomputable abbrev weightMass := FrontierModel.weightTotal
def classInterval (l h d a : Nat) := (Ioc l h).filter (fun n => n ≡ a [MOD d])
noncomputable def classMean (d a : Nat) : ℝ := if a.Coprime d then 1/(d.totient:ℝ) else 0

theorem model_class_error (R d a l h : Nat) (dp : 0<d) (dR : d≤R) (lh : l≤h) :
    |(∑ m∈classInterval l h d a, modelR R m)-((h:ℝ)-l)*classMean d a|≤weightMass R := by
  have H := ps_model_class_of R d a l h dp dR lh
  have dc : FrontierModel.dens d a = (classMean d a : ℂ) := by
    unfold FrontierModel.dens classMean; split <;> simp
  have c : classSum (model R) l h d a = ((∑ m∈classInterval l h d a, modelR R m : ℝ):ℂ) := by
    simp only [classSum,classInterval,model,Complex.ofReal_sum]
  rw [dc,c] at H
  simpa only [Nat.cast_sub lh, ←Complex.ofReal_natCast, ←Complex.ofReal_sub,←Complex.ofReal_mul,
    Complex.norm_real,Real.norm_eq_abs] using H

theorem model_coefficient (n R : Nat) :
    sing R n = ∑ d∈Icc 1 R, modelWeight R d * classMean d n := by
  unfold sing
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [show classMean d n = ∑ z∈Icc 1 R, modelWeight R z * gterm z d n by
    exact (PowerSavingGap.model_class_density R d n (mem_Icc.mp hd).1 (mem_Icc.mp hd).2).symm,Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem model_interval (n R l h : Nat) (lh : l≤h) (hn : h≤n) :
    |(∑ m∈Ioc l h, modelR R m*modelR R (n-m)) - ((h:ℝ)-l)*sing R n|≤(weightMass R)^2 := by
  let D:=Icc 1 R
  let T:=Ioc l h
  let C:=fun d e : Nat => (((T.filter (fun m => d∣m ∧ e∣n-m)).card:Nat):ℝ)
  have terms : (∑ m∈T, modelR R m*modelR R (n-m)) =
      ∑ d∈D, ∑ e∈D, modelWeight R d * modelWeight R e * C d e := by
    exact pair_expand T D id (fun m=>n-m) (modelWeight R)
  rw [show (∑ m∈Ioc l h, modelR R m*modelR R (n-m)) = _ from terms]
  suffices B : ∀ d∈D, ∀ e∈D, |C d e-((h:ℝ)-l)*gterm d e n|≤1 by
    simpa only [one_mul,sing,weightMass,weightTotal,D] using quad_error D (modelWeight R) C (fun d e => gterm d e n) ((h:ℝ)-l) 1 B
  intro d hd e he
  have eq : T.filter (fun m => d∣m ∧ e∣n-m) =
      T.filter (fun m => m ≡ 0 [MOD d] ∧ m ≡ n [MOD e]) := by
    apply filter_congr
    intro m hm
    have mn := (mem_Ioc.mp hm).2.trans hn
    rw [Nat.modEq_zero_iff_dvd,Nat.modEq_iff_dvd' mn]
  unfold C
  rw [eq]
  exact card_pair_bound l h d e n (mem_Icc.mp hd).1 (mem_Icc.mp he).1 lh

theorem expand_reflected (f : Nat → ℝ) (n R l h : Nat) (hn : h≤n) :
    (∑ m∈Ioc l h, f m*modelR R (n-m)) =
      ∑ d∈Icc 1 R, modelWeight R d*(∑ m∈classInterval l h d n,f m) := by
  classical
  unfold modelR
  simp_rw [Finset.sum_filter,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro d hd
  simp only [classInterval,sum_filter,mul_sum]
  apply sum_congr rfl
  intro m hm
  have equiv := Nat.modEq_iff_dvd' ((mem_Ioc.mp hm).2.trans hn) (n:=d)
  by_cases h : d ∣ n-m
  · simp [h,equiv.mpr h,mul_comm]
  · simp [h,mt equiv.mp h]

/-- A prefix estimate in the actual residue class, uniform in the residue.
A nonunit is covered by the public nonunit Mangoldt bound. -/
def GRH : Prop := ∀ (Q : Nat) [NeZero Q] (χ : DirichletCharacter ℂ Q) (s : ℂ),
    0<s.re → s.re<1 → χ.LFunction s=0 → s.re=1/2
noncomputable def XL (X : Nat) := Real.log (2*(X:ℝ)*X)+1

private theorem class_coprime {d i a : Nat} (eq : i≡a [MOD d]) :
    i.Coprime d ↔ a.Coprime d := by
  change i%d=a%d at eq
  change Nat.gcd i d=1 ↔ Nat.gcd a d=1
  rw [Nat.gcd_comm i d,Nat.gcd_comm a d,Nat.gcd_rec d i,Nat.gcd_rec d a,eq]

theorem ap_log_bound (grh : GRH) :
    ∃ C : ℝ, 1≤C ∧ ∀ {X d : Nat}, 2≤X → 0<d → (d:ℝ)≤Real.sqrt X →
      ∀ (z a : Nat), z≤X →
      |(∑ m∈classInterval 0 z d a,vonMangoldt m)-(z:ℝ)*classMean d a| ≤
        C*Real.sqrt X*(XL X)^2 := by
  obtain ⟨C,cp,est⟩ := Conjectures.Goldbach.GrhProgressionError grh
  refine ⟨C+2,by linarith,?_⟩
  intro X d hX hd small z a hz
  have xr : (2:ℝ)≤X := by exact_mod_cast hX
  have dx : (d:ℝ)≤X := small.trans (Real.sqrt_le_self_iff.mpr (Or.inr (by linarith)))
  have lp : 1≤XL X := by
    unfold XL
    linarith [Real.log_nonneg (by nlinarith : (1:ℝ)≤2*(X:ℝ)*X)]
  have sqrt1 : 1≤Real.sqrt X := by exact (Real.le_sqrt (by norm_num) (by positivity)).2 (by linarith)
  have den : (1:ℝ)≤d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have unitMean : 0≤classMean d a ∧ classMean d a≤1 := by
    unfold classMean
    split
    · exact ⟨by positivity,(one_div_le_one_div_of_le zero_lt_one den).trans_eq (by norm_num)⟩
    · exact ⟨le_rfl,zero_le_one⟩
  have budget : 1≤(C+2)*Real.sqrt X*(XL X)^2 :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by linarith) sqrt1) (one_le_pow₀ lp)
  rcases Nat.lt_or_ge z 2 with tiny|z2
  · have empty : (∑ m∈classInterval 0 z d a,vonMangoldt m)=0 := by
      apply sum_eq_zero
      intro m hm
      obtain ⟨lo,top⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      have : m=1 := by omega
      simp [this]
    rw [empty,zero_sub,abs_neg,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) unitMean.1)]
    have z1 : (z:ℝ)≤1 := by exact_mod_cast (show z≤1 by omega)
    exact (mul_le_one₀ z1 unitMean.1 unitMean.2).trans budget
  have zr : (2:ℝ)≤z := by exact_mod_cast z2
  have hsum : (∑ m∈classInterval 0 z d a,vonMangoldt m) =
      ∑ m∈(range (z+1)).filter (fun m=>m%d=a%d),vonMangoldt m := by
    apply sum_subset_zero_on_sdiff
    · intro m hm
      obtain ⟨i,c⟩:=mem_filter.mp hm
      exact mem_filter.mpr ⟨mem_range.mpr (by have := (mem_Ioc.mp i).2;omega),c⟩
    · intro m hm
      obtain ⟨i,off⟩:=mem_sdiff.mp hm
      obtain ⟨i,eq⟩:=mem_filter.mp i
      have zero : m=0 := by by_contra! nz; exact off (mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.pos_of_ne_zero nz,Nat.le_of_lt_succ (mem_range.mp i)⟩,eq⟩)
      simp [zero]
    · intro _ _;rfl
  rw [hsum]
  by_cases cop : a.Coprime d
  · rw [classMean,ite_eq_left cop,mul_one_div]
    apply (est d a z hd cop z2).trans
    have scale : Real.log (2*(d:ℝ)*z)≤XL X := by
      unfold XL
      have bound := Real.log_le_log (by positivity : (0:ℝ)<2*(d:ℝ)*z)
        (mul_le_mul (mul_le_mul_of_nonneg_left dx (by norm_num : (0:ℝ)≤2))
          (by exact_mod_cast hz : (z:ℝ)≤(X:ℝ)) (by positivity) (by positivity))
      linarith
    have big : 1≤(d:ℝ)*(z:ℝ) := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hd) (by linarith)
    have pos : 0≤Real.log (2*(d:ℝ)*z) := Real.log_nonneg (by nlinarith)
    apply mul_le_mul _ (pow_le_pow_left₀ pos scale 2) (sq_nonneg _) (by positivity)
    exact mul_le_mul (by linarith) (Real.sqrt_le_sqrt (by exact_mod_cast hz)) (Real.sqrt_nonneg _) (by positivity)
  · rw [classMean,ite_eq_right cop,mul_zero,sub_zero,abs_of_nonneg (sum_nonneg (fun _ _=>vonMangoldt_nonneg))]
    have incl : (range (z+1)).filter (fun m=>m%d=a%d) ⊆ (range (z+1)).filter (fun m:Nat=>¬m.Coprime d) := by
      intro m hm
      obtain ⟨hi,eq⟩:=mem_filter.mp hm
      exact mem_filter.mpr ⟨hi,fun h=>cop ((class_coprime eq).mp h)⟩
    apply (sum_le_sum_of_subset_of_nonneg incl (fun _ _ _=>vonMangoldt_nonneg)).trans
    apply (Conjectures.Goldbach.FiniteFixedNonunitMangoldt d z hd (by omega)).trans
    have piCount : d.primeFactors.card≤d := by
      have s : d.primeFactors⊆Icc 1 d := fun p hp => mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_le,Nat.le_of_mem_primeFactors hp⟩
      simpa using card_le_card s
    have ln : Real.log z ≤ XL X := by
      unfold XL
      have zz : (z:ℝ)≤2*(X:ℝ)*X := le_trans (by exact_mod_cast hz : (z:ℝ)≤X) (by nlinarith)
      linarith [Real.log_le_log (by linarith : (0:ℝ)<z) zz]
    have pc : (d.primeFactors.card:ℝ)≤Real.sqrt X := (by exact_mod_cast piCount : (d.primeFactors.card:ℝ)≤d).trans small
    have l2 : Real.log z ≤ (XL X)^2 := ln.trans (by nlinarith [sq_nonneg (XL X-1)])
    have mult := mul_le_mul pc l2 (Real.log_nonneg (by linarith)) (Real.sqrt_nonneg _)
    exact mult.trans (by nlinarith [mul_nonneg (show 0≤(C+2)-1 by linarith) (mul_nonneg (Real.sqrt_nonneg X) (sq_nonneg (XL X)))])

end SignedDensity
