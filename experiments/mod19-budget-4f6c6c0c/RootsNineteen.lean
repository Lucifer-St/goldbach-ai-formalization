import Mathlib

namespace RootsNineteen
open Real Complex Finset
noncomputable section

def z : ℂ := Complex.exp ((((Real.pi/9 : ℝ) : ℂ))*I)
def idx (n : ℕ) : Fin 18 := ⟨n%18,Nat.mod_lt _ (by decide)⟩
def v (k : Fin 18) : ℂ := z^k.val
theorem primitive : IsPrimitiveRoot z 18 := by
  have h:=Complex.isPrimitiveRoot_exp 18 (by decide)
  have eq : z=Complex.exp (2*(Real.pi:ℂ)*I/(18:ℕ)) := by
    unfold z
    congr 1
    push_cast
    ring
  exact eq ▸ h

theorem powers (n : ℕ) : z^n=v (idx n) := by
  unfold v idx
  change z^n=z^(n%18)
  rw [primitive.eq_orderOf]
  exact (pow_mod_orderOf z n).symm

theorem znorm : ‖z‖=1 := Complex.norm_exp_ofReal_mul_I _

private theorem cubic_increases {x y : ℝ} (lx : 1/2≤x) (ly : 0.9≤y) (xy : x<y) :
    4*x^3-3*x<4*y^3-3*y := by
  have y2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.9) ly 2
  have p : 0<4*(y^2+x*y+x^2)-3 := by
    nlinarith only [y2,sq_nonneg x,mul_nonneg (by linarith only [lx] : 0≤x) (by linarith only [ly] : 0≤y)]
  nlinarith only [mul_pos (sub_pos.mpr xy) p]

theorem generator_bounds :
    0.939692620785 ≤ z.re ∧ z.re ≤ 0.939692620787 ∧
    0.34202014330 ≤ z.im ∧ z.im ≤ 0.34202014335 := by
  let α:=Real.pi/9
  have pos : 0≤α := by dsimp [α];positivity
  have lim : α≤Real.pi := by dsimp [α];linarith only [Real.pi_pos]
  have cpos : (1/2:ℝ)≤Real.cos α := by
    rw [←Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi pos (by linarith only [Real.pi_pos])
      (by dsimp [α];linarith only [Real.pi_pos])
  have sp:=Real.sin_nonneg_of_nonneg_of_le_pi pos lim
  have trip : 4*(Real.cos α)^3-3*Real.cos α=1/2 := by
    rw [←Real.cos_three_mul,show 3*α=Real.pi/3 by dsimp [α];ring,Real.cos_pi_div_three]
  have lo : 0.939692620785 ≤ Real.cos α := by
    by_contra! small
    have m:=cubic_increases cpos (show (0.9:ℝ)≤0.939692620785 by norm_num) small
    linarith only [m,trip,show 4*(0.939692620785:ℝ)^3-3*0.939692620785<1/2 by norm_num]
  have hi : Real.cos α ≤ 0.939692620787 := by
    by_contra! big
    have m:=cubic_increases (show (1/2:ℝ)≤0.939692620787 by norm_num) (by linarith : (0.9:ℝ)≤Real.cos α) big
    linarith only [m,trip,show 1/2<4*(0.939692620787:ℝ)^3-3*0.939692620787 by norm_num]
  have cs:=Real.sin_sq_add_cos_sq α
  have lo2:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.939692620785) lo 2
  have hi2:=pow_le_pow_left₀ (by linarith only [lo] : 0≤Real.cos α) hi 2
  have sl : 0.34202014330≤Real.sin α := by
    nlinarith only [cs,hi2,sp,sq_nonneg (Real.sin α-0.34202014330)]
  have sh : Real.sin α≤0.34202014335 := by
    nlinarith only [cs,lo2,sp,sq_nonneg (Real.sin α-0.34202014335)]
  change _≤(Complex.exp ((α:ℂ)*I)).re ∧ _ ∧ _ ∧ _
  simpa only [z, Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im] using (And.intro lo ⟨hi,sl,sh⟩)

def highInts (k : Fin 18) : ℤ × ℤ := ![(1000000000000,0),(939692620786,342020143326),(766044443119,642787609687),(500000000000,866025403784),(173648177667,984807753012),(-173648177667,984807753012),(-500000000000,866025403784),(-766044443119,642787609687),(-939692620786,342020143326),(-1000000000000,0),(-939692620786,-342020143326),(-766044443119,-642787609687),(-500000000000,-866025403784),(-173648177667,-984807753012),(173648177667,-984807753012),(500000000000,-866025403784),(766044443119,-642787609687),(939692620786,-342020143326)] k
def lowInts (k : Fin 18) : ℤ × ℤ := ![(1000000,0),(939693,342020),(766044,642788),(500000,866025),(173648,984808),(-173648,984808),(-500000,866025),(-766044,642788),(-939693,342020),(-1000000,0),(-939693,-342020),(-766044,-642788),(-500000,-866025),(-173648,-984808),(173648,-984808),(500000,-866025),(766044,-642788),(939693,-342020)] k
def ref (k : Fin 18) : ℂ := ⟨(highInts k).1/1000000000000,(highInts k).2/1000000000000⟩

private theorem generator_error : ‖z-ref 1‖≤1/10000000000 := by
  obtain ⟨a,b,c,d⟩:=generator_bounds
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [Complex.sub_re,Complex.sub_im,ref]
  have rr : |z.re-(ref 1).re|≤0.000000000004 := by
    rw [abs_le]; norm_num [ref,highInts]; constructor <;> linarith
  have ii : |z.im-(ref 1).im|≤0.00000000003 := by
    rw [abs_le]; norm_num [ref,highInts]; constructor <;> linarith
  change |z.re-(ref 1).re|+|z.im-(ref 1).im| ≤ _
  linarith

private theorem ref_norm (k : Fin 18) : ‖ref k‖≤2 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases k <;> norm_num [ref,highInts]

private theorem ref_step (k : Fin 18) : ‖ref k*ref 1-ref (k+1)‖≤1/10000000000 := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  fin_cases k <;> norm_num [ref,highInts,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Fin.reduceFinMk]

theorem power_error (n : ℕ) : ‖z^n-ref (idx n)‖≤ (n:ℝ)/1000000000 := by
  induction n with
  | zero => norm_num [idx,ref,highInts,Complex.ext_iff]
  | succ n ih =>
    have nxt : idx (n+1)=idx n+1 := by apply Fin.ext;change (n+1)%18=(n%18+1)%18;omega
    rw [pow_succ,nxt]
    calc _ = ‖(z^n-ref (idx n))*z + ref (idx n)*(z-ref 1)+(ref (idx n)*ref 1-ref (idx n+1))‖ := by congr 1;ring
         _ ≤ (‖(z^n-ref (idx n))*z‖+‖ref (idx n)*(z-ref 1)‖)+‖ref (idx n)*ref 1-ref (idx n+1)‖ :=
           (norm_add_le ..).trans (add_le_add (norm_add_le ..) (le_refl _))
         _ ≤ _ := by
           rw [norm_mul,norm_mul,znorm,mul_one]
           have m:=mul_le_mul (ref_norm (idx n)) generator_error (norm_nonneg _) (by norm_num : (0:ℝ)≤2)
           have s:=ref_step (idx n)
           push_cast
           linarith

theorem approx (k : Fin 18) :
    |((lowInts k).1:ℝ)/1000000-(v k).re|≤1/1000000 ∧
    |((lowInts k).2:ℝ)/1000000-(v k).im|≤1/1000000 := by
  have eq : idx k.val=k := by apply Fin.ext;exact Nat.mod_eq_of_lt k.isLt
  have err:=power_error k.val
  rw [eq] at err
  have ee : (k.val:ℝ)≤17 := by exact_mod_cast (show k.val≤17 by have:=k.isLt;omega)
  have re := (Complex.abs_re_le_norm (z^k.val-ref k)).trans err
  have im := (Complex.abs_im_le_norm (z^k.val-ref k)).trans err
  simp only [Complex.sub_re,Complex.sub_im,abs_le] at re im
  have ints : |((lowInts k).1:ℝ)/1000000-(ref k).re|≤0.0000006 ∧
      |((lowInts k).2:ℝ)/1000000-(ref k).im|≤0.0000006 := by
    fin_cases k <;> norm_num [ref,highInts,lowInts]
  rcases ints with ⟨x,y⟩
  simp only [v,abs_le] at x y ⊢
  constructor <;> constructor <;> linarith

def lg (r : ℕ) := ([0,0,1,13,2,16,14,6,3,8,17,12,15,5,7,11,4,10,9]:List ℕ).getD r 0
def table (k : Fin 18) := (List.range 19).map (fun r=>if r=0 then (0,0) else lowInts (idx (k.val*lg r)))
abbrev Ch := DirichletCharacter ℂ 19

theorem classify (χ : Ch) : ∃ k : Fin 18,χ (2:ZMod 19)=v k := by
  have h : χ (2:ZMod 19)^18=1 := by rw [←map_pow, show (2:ZMod 19)^18=1 by decide,map_one]
  obtain ⟨n,hn,e⟩:=primitive.eq_pow_of_pow_eq_one h
  exact ⟨idx n,by first | exact e.symm.trans (powers n) | exact e.trans (powers n)⟩

theorem binds {χ : Ch} {k : Fin 18} (e : χ (2:ZMod 19)=v k) :
    ∀ r < 19, |(((table k).getD r (0,0)).1:ℝ)/1000000 - (χ (r:ZMod 19)).re| ≤ 1/1000000 ∧
      |(((table k).getD r (0,0)).2:ℝ)/1000000 - (χ (r:ZMod 19)).im| ≤ 1/1000000 := by
  intro r hr
  by_cases zero : r=0
  · subst r
    have hz : χ (0:ZMod 19)=0 := (χ.apply_eq_zero_iff (0:ℤ)).2 (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    simp [table,List.getD,hz]
  have allResidues : ∀ r : Fin 19,r.val≠0 → (r.val:ZMod 19)=2^(lg r.val) := by decide
  have turn : χ (r:ZMod 19)=v (idx (k.val*lg r)) := by
    calc _ = χ (2:ZMod 19)^(lg r) := by rw [←map_pow];exact congrArg χ (allResidues ⟨r,hr⟩ zero)
         _ = z^(k.val*lg r) := by rw [e,pow_mul];rfl
         _ = _ := powers _
  have lookup : (table k).getD r (0,0)=lowInts (idx (k.val*lg r)) := by
    simp [table,List.getD,List.getElem?_map,List.getElem?_range,hr,zero]
  rw [turn,lookup]
  exact approx _

theorem gen_ext {χ ψ : Ch} (e : χ (2:ZMod 19)=ψ (2:ZMod 19)) : χ=ψ := by
  apply DFunLike.ext
  intro r
  by_cases zero : r=0
  · subst r
    have atZero (η : Ch) : η (0:ZMod 19)=0 := (η.apply_eq_zero_iff (0:ℤ)).2 (by norm_num [Int.isCoprime_iff_gcd_eq_one])
    rw [atZero,atZero]
  have cover : ∀ r : ZMod 19,r≠0 → r=2^(lg r.val) := by decide
  calc χ r = χ (2:ZMod 19)^(lg r.val) := by rw [←map_pow];exact congrArg χ (cover r zero)
       _ = ψ r := by rw [e,←map_pow];exact congrArg ψ (cover r zero).symm

def label (χ : Ch) := Classical.choose (classify χ)
theorem mark (χ : Ch) : χ (2:ZMod 19)=v (label χ) := Classical.choose_spec (classify χ)
theorem inj : Function.Injective label := fun χ ψ e=>gen_ext ((mark χ).trans ((congrArg v e).trans (mark ψ).symm))
theorem label_nonzero {χ : Ch} (ne : χ≠1) : label χ≠0 := by
  intro h
  apply ne
  apply gen_ext
  rw [mark χ,h]
  change z^0=(1:Ch) ((2:ℕ):ZMod 19)
  rw [pow_zero]
  exact (MulChar.one_apply ((ZMod.isUnit_iff_coprime 2 19).mpr (by decide))).symm

#print axioms binds
end
end RootsNineteen

