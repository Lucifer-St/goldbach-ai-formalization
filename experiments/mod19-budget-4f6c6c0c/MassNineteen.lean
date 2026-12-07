import Zeros19
import PublishedRouteCore
import PublishedRouteCore
noncomputable section
namespace MassNineteen
open Real Complex Finset RootsNineteen Zeros19 Conjectures.Goldbach.GmUnsmoothPsiApAux
open ModSixteenLowFinal
def fee (k : Fin 18) : ℝ := ![0,0,0,51/10,0,16,36/5,36/5,0,36/5,0,36/5,36/5,16,0,51/10,0,0] k
theorem fee_nn (k : Fin 18) : 0≤fee k := by fin_cases k <;> norm_num [fee]
theorem total : ∑ χ∈(univ:Finset Ch).erase 1,fee (label χ) ≤ 79 := by
  classical
  calc _ = ∑ k∈((univ:Finset Ch).erase 1).image label,fee k := (sum_image (fun _ _ _ _ e=>inj e)).symm
       _ ≤ ∑ k : Fin 18,fee k := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun k _ _=>fee_nn k)
       _ ≤ 79 := by norm_num [Fin.sum_univ_succ,fee]
theorem cond {χ : Ch} (ne : χ≠1) : χ.conductor=19 := ((Nat.dvd_prime (by decide : Nat.Prime 19)).mp χ.conductor_dvd_level).resolve_left (fun e=>ne (χ.eq_one_iff_conductor_eq_one.mpr e))
theorem count19 : nUpper 19 2 < 9 := by
  have pe : 38/(2*Real.pi*Real.exp 1) ≤ (2.3:ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h:=mul_le_mul Real.pi_gt_d4.le Real.exp_one_gt_d9.le (by norm_num) (by positivity)
    linarith
  have lp := (Real.log_le_sub_one_of_pos (by positivity : 0<38/(2*Real.pi*Real.exp 1))).trans (sub_le_sub_right pe 1)
  have pp : 2/Real.pi ≤ (0.64:ℝ) := (div_le_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  have prod := (mul_le_mul_of_nonneg_left lp (by positivity : 0≤2/Real.pi)).trans (mul_le_mul_of_nonneg_right pp (by norm_num))
  have log38 := (logLo_le_log_le_logHi (n:=38) (by decide)).2
  norm_num [logHi] at log38
  unfold nUpper
  norm_num only [Nat.cast_ofNat,show (19:ℝ)*2=38 by norm_num]
  linarith
theorem hlow (grh : GRHHyp) (χ : Ch) (ne : χ≠1) (Z : Finset ℂ) (_ : NeZero χ.conductor)
    (hz : ∀ z:ℂ,z∈Z ↔ 0<z.re ∧ z.re<1 ∧ |z.im|≤2 ∧ χ.primitiveCharacter.LFunction z=0) :
    ∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)/‖z‖ ≤ fee (label χ) := by
  have pr:=χ.primitiveCharacter_isPrimitive
  have nc : χ.primitiveCharacter≠1 := prim_ne_one (χ:=χ) (by rw [cond ne];decide)
  have e : χ.primitiveCharacter (2:ZMod χ.conductor)=v (label χ) := by
    have ha:=χ.primitiveCharacter_apply_of_isCoprime (a:=(2:ℤ)) (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    simpa using ha.trans (mark χ)
  have nz : label χ≠0 := RootsNineteen.label_nonzero ne
  have re (z) (h : z∈Z) : z.re=1/2 := by
    obtain ⟨l,u,_,v⟩:=(hz z).mp h
    exact GoldbachR581.Triangular.re_eq_half_of_grh grh pr l u v
  have avoid (z) (h : z∈Z) (pos : 0<height (label χ)) : height (label χ) < |z.im| := by
    by_contra! ht
    have hi := Zeros19.safe_values (cond ne) _ nc _ e pos _ ht
    have zz : z=(1/2:ℂ)+(z.im:ℂ)*I := Complex.ext (by simp [re z h]) (by simp)
    exact hi (zz ▸ ((hz z).mp h).2.2.2)
  have nle := zeroCount_le_nUpper _ pr Z hz (v:=2) le_rfl le_rfl
  rw [Finset.filter_true_of_mem (fun z h=>((hz z).mp h).2.2.1)] at nle
  rw [show nUpper χ.conductor 2=nUpper 19 2 by rw [cond ne]] at nle
  have mass : (∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)) ≤ 8 := by
    rw [←Nat.cast_sum] at nle ⊢
    have h : (∑ z∈Z,analyticOrderNatAt χ.primitiveCharacter.LFunction z)<9 := by exact_mod_cast nle.trans_lt count19
    exact_mod_cast (by omega : (∑ z∈Z,analyticOrderNatAt χ.primitiveCharacter.LFunction z)≤8)
  have bound (b : ℝ) (hb : 0≤b) (point : ∀ z∈Z,1≤b*‖z‖) :
      ∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)/‖z‖ ≤ 8*b := by
    calc _ ≤ ∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)*b := by
            apply sum_le_sum
            intro z h
            rw [div_eq_mul_inv]
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            rw [inv_eq_one_div,div_le_iff₀ (by linarith [half_le_norm_of_re_eq_half (re z h)] : 0<‖z‖)]
            exact point z h
         _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right mass hb
  have general := bound 2 (by norm_num) (fun z h=>by linarith [half_le_norm_of_re_eq_half (re z h)])
  by_cases strong : height (label χ)=2
  · have empty : Z=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun z h=>by
      have x:=avoid z h (by rw [strong];norm_num);rw [strong] at x;exact (not_lt.mpr ((hz z).mp h).2.2.1) x)
    rw [empty,sum_empty];exact fee_nn _
  have bounded_height (b h r : ℝ) (posr : 0≤r) (hb : 1≤b*r) (br : r^2≤1/4+h^2)
      (hpos : 0<h) (eq : height (label χ)=h) : (∑ z∈Z,(analyticOrderNatAt χ.primitiveCharacter.LFunction z:ℝ)/‖z‖)≤8*b := by
    have b0 : 0≤b := by by_contra! x; nlinarith only [mul_nonpos_of_nonpos_of_nonneg x.le posr,hb]
    apply bound b b0
    intro z hz
    have tall:=avoid z hz (by rwa [eq])
    rw [eq] at tall
    have sqim := pow_le_pow_left₀ hpos.le tall.le 2
    rw [sq_abs] at sqim
    have ns : r^2≤‖z‖^2 := by
      rw [Complex.sq_norm,Complex.normSq_apply,re z hz]
      nlinarith only [br,sqim]
    have nr := (sq_le_sq₀ posr (norm_nonneg z)).mp ns
    exact hb.trans (mul_le_mul_of_nonneg_left nr b0)
  by_cases w : height (label χ)=3/2
  · have t:=bounded_height (51/80) (3/2) 1.58 (by norm_num) (by norm_num) (by norm_num) (by norm_num) w
    have f (k : Fin 18) (hk : height k=3/2) : fee k=51/10 := by
      fin_cases k <;> norm_num [height,fee] at *
    rw [f _ w];linarith only [t]
  by_cases one : height (label χ)=1
  · have t:=bounded_height (9/10) 1 1.115 (by norm_num) (by norm_num) (by norm_num) (by norm_num) one
    have f (k : Fin 18) (hk : height k=1) : fee k=36/5 := by
      fin_cases k <;> norm_num [height,fee] at *
    rw [f _ one];linarith only [t]
  have f (k : Fin 18) (nn : k≠0) (a : height k≠2) (b : height k≠3/2) (c : height k≠1) : fee k=16 := by
    fin_cases k <;> norm_num [height,fee] at *
  rw [f _ nz strong w one]
  linarith only [general]

#print axioms hlow
end MassNineteen
end
