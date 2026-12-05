import ArithmeticPrefixes

namespace SignedDensity
open Finset FrontierModel FrontierModel.ModelCount ArithmeticFunction
open scoped BigOperators

noncomputable def remainder (R n : Nat) := vonMangoldt n - modelR R n
noncomputable def variation (w : Nat → ℝ) (h : Nat) :=
  |w h|+∑ j∈range (h-1),|w (j+2)-w (j+1)|

private theorem range_succ_eq_Ioc {E : Type*} [AddCommMonoid E] (n : Nat) (f : Nat → E) :
    (∑ j∈range n, f (j+1))=∑ m∈Ioc 0 n, f m := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    simpa using (sum_Ioc_consecutive f (Nat.zero_le n) (Nat.le_succ n))

theorem abel (w f : Nat → ℝ) {h : Nat} {B : ℝ} (b0 : 0≤B)
    (prefixes : ∀ j≤h, |∑ m∈Ioc 0 j,f m|≤B) :
    |∑ m∈Ioc 0 h,w m*f m|≤variation w h*B := by
  cases h with
  | zero => simp [variation]; positivity
  | succ h =>
    have ab := Finset.sum_range_by_parts (fun j => w (j+1)) (fun j => f (j+1)) (h+1)
    simp only [smul_eq_mul,Nat.add_sub_cancel] at ab
    rw [show (∑ j∈range (h+1),w (j+1)*f (j+1))=∑ m∈Ioc 0 (h+1),w m*f m from
      range_succ_eq_Ioc _ (fun m => w m*f m)] at ab
    simp_rw [range_succ_eq_Ioc] at ab
    rw [ab]
    apply (abs_sub ..).trans
    unfold variation
    rw [add_mul,abs_mul,Finset.sum_mul,Nat.add_sub_cancel]
    apply add_le_add (mul_le_mul_of_nonneg_left (prefixes _ le_rfl) (abs_nonneg _))
    apply (Finset.abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (prefixes _ (by have:=mem_range.mp hj;omega)) (abs_nonneg _)

private theorem mixed_prefix (N R h : Nat) (hN : h≤N) (E : ℝ)
    (ap : ∀ d∈Icc 1 R, |(∑ m∈classInterval 0 h d N,remainder R m)|≤E) :
    |∑ m∈Ioc 0 h,remainder R m*modelR R (N-m)| ≤ weightMass R * E := by
  rw [expand_reflected _ _ _ _ _ hN]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  unfold weightMass weightTotal
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro d hd
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ap d hd) (abs_nonneg _)

private theorem reflect_interval (N : Nat) (f : Nat → ℝ) :
    (∑ m∈Ioc 0 (N-1),f m)=(∑ m∈Ioc 0 (N-1),f (N-m)) := by
  symm
  apply sum_bij' (fun m _ => N-m) (fun m _ => N-m)
  · intro m hm;obtain ⟨_,_⟩:=mem_Ioc.mp hm; apply mem_Ioc.mpr; omega
  · intro m hm;obtain ⟨_,_⟩:=mem_Ioc.mp hm; apply mem_Ioc.mpr; omega
  · intro m hm;obtain ⟨_,_⟩:=mem_Ioc.mp hm; omega
  · intro m hm;obtain ⟨_,_⟩:=mem_Ioc.mp hm; omega
  · intro _ _;rfl

private def paired (N : Nat) (w f g : Nat → ℝ) : ℝ :=
  ∑ m∈Ioc 0 (N-1),w m*(f m*g (N-m))

private theorem paired_comm (N : Nat) (w f g : Nat → ℝ)
    (sym : ∀ m∈Ioc 0 (N-1),w (N-m)=w m) : paired N w f g=paired N w g f := by
  unfold paired
  calc _ = _ := reflect_interval N (fun m=>w m*(f m*g (N-m)))
       _ = _ := by
         apply sum_congr rfl
         intro m hm
         rw [sym m hm,show N-(N-m)=m by obtain ⟨_,_⟩:=mem_Ioc.mp hm;omega,mul_comm (f (N-m))]

private theorem centered_algebra (N : Nat) (w f g d : Nat → ℝ)
    (hd : ∀ m,d m=f m-g m) (sym : ∀ m∈Ioc 0 (N-1),w (N-m)=w m) (M : ℝ) :
    paired N w f f - paired N w d d - M*(∑ m∈Ioc 0 (N-1),w m) =
    (∑ m∈Ioc 0 (N-1),w m*(g m*g (N-m)-M))+paired N w d g+paired N w d g := by
  calc _ = (∑ m∈Ioc 0 (N-1), w m*(g m*g (N-m)-M))+paired N w d g+paired N w g d := by
             unfold paired
             rw [Finset.mul_sum,←sum_sub_distrib,←sum_sub_distrib,←sum_add_distrib,←sum_add_distrib]
             apply sum_congr rfl
             intro m _
             simp only [hd]
             ring
       _ = _ := congrArg (fun t=>_+t) (paired_comm N w g d sym)

private theorem center_bound {x y V W B : ℝ} (hx : |x|≤V*W^2) (hy : |y|≤V*(W*B)) :
    |x+y+y|≤V*(2*W*B+W^2) := by
  calc _ ≤ |x|+|y|+|y| := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
       _ ≤ _ := add_le_add (add_le_add hx hy) hy
       _ = _ := by ring

private theorem centered_model_prefix (N R j : Nat) (hj : j≤N-1) :
    |∑ m∈Ioc 0 j, (modelR R m*modelR R (N-m)-GoldbachDensity.truncatedSingular N R)|≤(weightMass R)^2 := by
  have z:=model_interval N R 0 j (Nat.zero_le _) (by omega)
  rw [model_singular_eq] at z
  simpa only [sum_sub_distrib,Finset.sum_const,Nat.card_Ioc,Nat.sub_zero,Nat.cast_zero,
    sub_zero,nsmul_eq_mul] using z

theorem pointwise_centering (N R : Nat) (w : Nat → ℝ) (sym : ∀ m∈Ioc 0 (N-1),w (N-m)=w m)
    {B : ℝ} (b0 : 0≤B)
    (ap : ∀ h≤N, ∀ d∈Icc 1 R, |(∑ j∈classInterval 0 h d N,remainder R j)|≤B) :
    |(∑ m∈Ioc 0 (N-1),w m*(vonMangoldt m*vonMangoldt (N-m))) -
     (∑ m∈Ioc 0 (N-1),w m*(remainder R m*remainder R (N-m))) -
     (GoldbachDensity.truncatedSingular N R)*(∑ m∈Ioc 0 (N-1),w m)| ≤
      variation w (N-1)*(2*weightMass R*B+(weightMass R)^2) := by
  have mass_nonneg : 0≤weightMass R := sum_nonneg (fun _ _=>abs_nonneg _)
  have cross := abel w (fun m=>remainder R m*modelR R (N-m)) (h:=N-1)
      (mul_nonneg mass_nonneg b0) (fun j hj=>mixed_prefix N R j (by omega) B (ap j (by omega)))
  have main := abel w (fun m=>modelR R m*modelR R (N-m)-GoldbachDensity.truncatedSingular N R)
      (h:=N-1) (sq_nonneg _) (centered_model_prefix N R)
  exact (congrArg abs (centered_algebra N w (fun m=>vonMangoldt m) (modelR R) (remainder R)
    (fun _=>rfl) sym (GoldbachDensity.truncatedSingular N R))).le.trans (center_bound main cross)

theorem actual_prefixes (grh : GRH) :
    ∃ C:ℝ, 1≤C ∧ ∀ {X R N : Nat}, 2≤X → (R:ℝ)≤Real.sqrt X → N≤X →
      ∀ h≤N, ∀ d∈Icc 1 R, |∑ j∈classInterval 0 h d N,remainder R j|≤
        C*Real.sqrt X*(XL X)^2+weightMass R := by
  obtain ⟨C,hC,H⟩:=ap_log_bound grh
  refine ⟨C,hC,?_⟩
  intro X R N x2 cut nx z zn d hd
  obtain ⟨d1,dq⟩:=mem_Icc.mp hd
  have P:=H x2 d1 ((Nat.cast_le.mpr dq).trans cut) z N (zn.trans nx)
  have G:=model_class_error R d N 0 z d1 dq (Nat.zero_le _)
  simp only [Nat.cast_zero,sub_zero] at G
  unfold remainder
  rw [sum_sub_distrib]
  calc _ = |((∑ j∈classInterval 0 z d N,vonMangoldt j)-(z:ℝ)*classMean d N)-
      ((∑ j∈classInterval 0 z d N,modelR R j)-(z:ℝ)*classMean d N)| := by congr 1;ring
       _ ≤ _ := abs_sub .. |>.trans (add_le_add P G)

theorem actual_centering (grh : GRH) :
    ∃ C : ℝ, 1≤C ∧ ∀ {X N R : Nat}, 2≤X → N≤X → (R:ℝ)≤Real.sqrt X →
      ∀ w : Nat → ℝ, (∀ m∈Ioc 0 (N-1), w (N-m)=w m) →
        |(∑ m∈Ioc 0 (N-1),w m*(vonMangoldt m*vonMangoldt (N-m))) -
        (∑ m∈Ioc 0 (N-1),w m*(remainder R m*remainder R (N-m))) -
        GoldbachDensity.truncatedSingular N R*(∑ m∈Ioc 0 (N-1),w m)| ≤
        variation w (N-1)*(2*weightMass R*(C*Real.sqrt X*(XL X)^2+weightMass R)+(weightMass R)^2) := by
  obtain ⟨C,hC,P⟩:=actual_prefixes grh
  refine ⟨C,hC,?_⟩
  intro X N R hX hN hR w hsym
  have nonneg : 0≤weightMass R := sum_nonneg (fun _ _=>abs_nonneg _)
  have c0 : 0≤C := by linarith
  exact pointwise_centering N R w hsym (by positivity) (P hX hR hN)

#print axioms actual_centering
end SignedDensity
