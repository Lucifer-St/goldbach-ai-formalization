import FrozenWindow
import PointwiseCentering
namespace SignedDensity
open MeasureTheory LiLiuRank.SignedBinFacts Finset

private theorem profile_lip : ∃ C : ℝ, 0<C ∧ ∀ x y : ℝ, |profile x-profile y|≤C*|x-y| := by
  obtain ⟨K,hK⟩:=ContDiff.lipschitzWith_of_hasCompactSupport profile_compact (profile_smooth (n:=1)) (by norm_num)
  refine ⟨(K:ℝ)+1,by positivity,?_⟩
  intro x y
  have b : |profile x-profile y|≤(K:ℝ)*|x-y| := by simpa only [Real.dist_eq] using hK.dist_le_mul x y
  exact b.trans
    (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ)≤K+1) (abs_nonneg _))

theorem window_lip : ∃ C : ℝ, 0<C ∧ ∀ {l : Nat}, 0<l → ∀ i : Fin (2*l), ∀ x y : ℝ,
    |(bump l i x)^2-(bump l i y)^2|≤C*(l:ℝ)^2*|x-y| := by
  obtain ⟨K,hK,H⟩:=profile_lip
  have Ap:=mass_bounds.1
  refine ⟨256*K/A,by positivity,?_⟩
  intro l hl i x y
  let a:=leftEdge l i
  let w:=width l
  have wp : 0<w := width_pos hl
  have lp : (0:ℝ)<l := Nat.cast_pos.mpr hl
  have L:=H ((x-a)/w) ((y-a)/w)
  have R:=H ((1-x-a)/w) ((1-y-a)/w)
  rw [show (x-a)/w-(y-a)/w=(x-y)/w by ring, abs_div,abs_of_pos wp] at L
  rw [show (1-x-a)/w-(1-y-a)/w=-((x-y)/w) by ring,abs_neg,abs_div,abs_of_pos wp] at R
  rw [bump_sq_split hl i x,bump_sq_split hl i y,←sub_div,abs_div]
  change |(profile ((x-a)/w)+profile ((1-x-a)/w))-(profile ((y-a)/w)+profile ((1-y-a)/w))| / |2*w*A| ≤ _
  rw [abs_of_pos (by positivity : 0<2*w*A),div_le_iff₀ (by positivity)]
  calc _ = |(profile ((x-a)/w)-profile ((y-a)/w))+(profile ((1-x-a)/w)-profile ((1-y-a)/w))| := by congr 1;ring
       _ ≤ _ := (abs_add_le ..).trans (add_le_add L R)
       _ = _ := by dsimp [w,width];field_simp;ring

private theorem lip_cont {f : ℝ → ℝ} {K : ℝ} (k0 : 0≤K)
    (lip : ∀ x y, |f x-f y|≤K*|x-y|) : Continuous f := by
  let C : NNReal := ⟨K,k0⟩
  have lips : LipschitzWith C f := LipschitzWith.of_dist_le_mul (by
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact lip x y)
  exact lips.continuous

/-- Right endpoints on a unit interval; after rescaling to [0,N] the total error is at most K. -/
theorem sampled_integral (N : Nat) (np : 0<N) (f : ℝ → ℝ) {K : ℝ}
    (k0 : 0≤K) (lip : ∀ x y, |f x-f y|≤K*|x-y|) :
    |(∑ j∈range N,f (((j+1:Nat):ℝ)/N))-(N:ℝ)*(∫ x in (0:ℝ)..1,f x)|≤K := by
  have nr : 0<(N:ℝ) := Nat.cast_pos.mpr np
  let g := fun x:ℝ=>f (x/N)
  let a := fun j : Nat=>(j:ℝ)
  have cont : Continuous g := (lip_cont k0 lip).comp (continuous_id.div_const _)
  have parts := intervalIntegral.sum_integral_adjacent_intervals (a:=a) (n:=N)
    (μ:=volume) (fun _ _=>cont.intervalIntegrable _ _)
  have whole : (∫ x in a 0..a N,g x)=(N:ℝ)*(∫ x in (0:ℝ)..1,f x) := by
    simpa only [a,Nat.cast_zero,zero_div,div_self nr.ne',smul_eq_mul] using
      (intervalIntegral.integral_comp_div (a:=0) (b:=(N:ℝ)) f nr.ne')
  rw [←whole,←parts,←sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have one (j : Nat) : |f (((j+1:Nat):ℝ)/N) - (∫ x in a j..a (j+1),g x)|≤K/N := by
    have cell : a (j+1)-a j=1 := by simp [a]
    have ordered : a j ≤ a (j+1) := by simp [a]
    have ile := intervalIntegral.norm_integral_le_of_norm_le_const (a:=a j) (b:=a (j+1))
      (f:=fun x:ℝ=>g (a (j+1))-g x) (C:=K/N) (by
        intro x hx
        rw [Set.uIoc_of_le ordered] at hx
        have dx : |a (j+1)-x|≤1 := by rw [abs_of_nonneg (sub_nonneg.mpr hx.2)];linarith [hx.1]
        rw [Real.norm_eq_abs]
        change |f (a (j+1)/N)-f (x/N)|≤_
        apply (lip _ _).trans
        rw [←sub_div,abs_div,abs_of_pos nr,←mul_div_assoc]
        exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left dx k0).trans_eq (mul_one _)) nr.le)
    rw [intervalIntegral.integral_sub intervalIntegrable_const (cont.intervalIntegrable ..),
      intervalIntegral.integral_const,cell,one_smul,abs_one,mul_one,Real.norm_eq_abs] at ile
    exact ile
  exact (sum_le_sum (fun j _=>one j)).trans_eq (by simp [nr.ne',field])

private theorem right_sum (N : Nat) (f : Nat → ℝ) :
    (∑ j∈range N,f (j+1))=∑ j∈Ioc 0 N,f j := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; simpa using sum_Ioc_consecutive f (Nat.zero_le n) (Nat.le_succ n)

theorem frozen_sum_and_variation : ∃ C : ℝ, 0<C ∧ ∀ {N l : Nat}, 0<N → 0<l →
    ∀ i : Fin (2*l), let w:=fun m : Nat=>(bump l i ((m:ℝ)/N))^2
      |(∑ m∈Ioc 0 (N-1),w m)-(N:ℝ)|≤C*(l:ℝ)^2 ∧ variation w (N-1)≤2*C*(l:ℝ)^2 := by
  obtain ⟨C,c0,H⟩:=window_lip
  refine ⟨C,c0,?_⟩
  intro N l np hl i w
  let f := fun x:ℝ=>(bump l i x)^2
  have nr : 0<(N:ℝ) := Nat.cast_pos.mpr np
  have price : 0≤C*(l:ℝ)^2 := by positivity
  have end0 : f 1=0 := by
    have h : bump l i 1=0 := by by_contra h; have:= (bump_support hl i h).2.1; norm_num at this
    simp [f,h]
  have wN : w N=0 := by change f ((N:ℝ)/N)=0; rwa [div_self nr.ne']
  have normed : (∫ x in (0:ℝ)..1,f x)=1 := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset]
    · exact bump_normalized hl i
    · intro x hx
      have b : bump l i x≠0 := by intro h;exact hx (by simp [f,h])
      obtain ⟨a,z,_⟩:=bump_support hl i b
      exact ⟨by linarith,by linarith⟩
  have prev : N-1+1=N := by omega
  have all := sampled_integral N np f price (H hl i)
  rw [normed,mul_one] at all
  change |(∑ j∈range N,w (j+1))-(N:ℝ)|≤_ at all
  rw [right_sum] at all
  have endpoint : (∑ m∈Ioc 0 (N-1),w m)=(∑ m∈Ioc 0 N,w m) := by
    have both:=sum_Ioc_consecutive w (Nat.zero_le (N-1)) (Nat.sub_le N 1)
    have singleton : Ioc (N-1) N={N} := by ext m; simp;omega
    simpa only [singleton,sum_singleton,wN,add_zero] using both
  refine ⟨endpoint ▸ all,?_⟩
  have step (j : Nat) : |w (j+1)-w j|≤(C*(l:ℝ)^2)/(N:ℝ) := by
    apply (H hl i _ _).trans
    rw [←sub_div,abs_div,abs_of_pos nr,Nat.cast_add_one,add_sub_cancel_left,abs_one,mul_one_div]
  have last := step (N-1)
  rw [prev,wN,zero_sub,abs_neg] at last
  unfold variation
  have pieces := sum_le_sum (s:=(range (N-1-1))) (fun j _=>step (j+1))
  simp only [sum_const,card_range,nsmul_eq_mul] at pieces
  have len : ((N-1-1:Nat):ℝ)≤(N:ℝ) := by exact_mod_cast (show N-1-1≤N by omega)
  have per := div_nonneg price nr.le
  have ls : |w (N-1)|≤C*(l:ℝ)^2 := last.trans (div_le_self price (by exact_mod_cast np))
  have ss := pieces.trans (mul_le_mul_of_nonneg_right len per)
  rw [mul_comm (N:ℝ) (_ / _),div_mul_cancel₀ _ nr.ne'] at ss
  linarith

#print axioms frozen_sum_and_variation
end SignedDensity
