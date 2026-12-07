import SharpNineteen
noncomputable section
namespace BoxesNineteen
open Complex Real Finset Conjectures.Goldbach.GmUnsmoothPsiApAux ModSixteenRoute ModSixteenAnalyticTail
def box (A B q K P : ℕ) : ℝ := (K:ℝ)*SharpNineteen.chiTermBox19 A B 32 q 20+1.001*(P:ℝ)
theorem factor {x : ℝ} (hx : 300000000000≤x) :
    Real.exp (32/√x/2)*(1+(32/√x)^2/32) ≤ 1.001 := by
  have hs : 540000≤√x := Real.le_sqrt_of_sq_le (by linarith only [hx])
  have sd : 32/√x ≤ 1/16000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have sd0 : 0≤32/√x := by positivity
  have sq : (32/√x)^2 ≤ (1/16000:ℝ)^2 := by gcongr
  have he:=exp_sub_one_le_of_nonneg_le_half (u:=32/√x/2) (by positivity) (by linarith)
  have eu : Real.exp (32/√x/2) ≤ 1.00004 := by nlinarith
  have f : 1+(32/√x)^2/32 ≤ 1.00001 := by linarith
  exact (mul_le_mul eu f (by positivity) (by norm_num)).trans (by norm_num)
theorem sum_box {q A B K P : ℕ} [NeZero q] (hq2 : 2≤q) (hq16 : q≤19)
    (hA : 300000000000≤A) (x : ℝ) (lo : (A:ℝ)≤x) (hi : x≤(B:ℝ))
    (fee : DirichletCharacter ℂ q→ℝ) (hc : ∀ χ : DirichletCharacter ℂ q,χ≠1 → χ.conductor=q)
    (hK : ((univ:Finset (DirichletCharacter ℂ q)).erase 1).card=K)
    (hnn : ∀ χ,0≤fee χ) (hp : ∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,fee χ ≤ P) :
    ∑ χ∈(univ:Finset (DirichletCharacter ℂ q)).erase 1,chiTermP x 32 χ.conductor 2 (fee χ) ≤ box A B q K P := by
  let F:Finset (DirichletCharacter ℂ q):=univ.erase 1
  have hterm:=SharpNineteen.term19 hA lo hi (c:=32) (by decide) (by decide) (q:=q) (pT:=20) hq2 hq16
      (by decide) (by decide) (by decide)
  rw [show ((20:ℕ):ℝ)/10=2 by norm_num] at hterm
  have scale:=factor ((show (300000000000:ℝ)≤(A:ℝ) by exact_mod_cast hA).trans lo)
  have one (χ) (h : χ∈F) : chiTermP x 32 χ.conductor 2 (fee χ) ≤ SharpNineteen.chiTermBox19 A B 32 q 20+1.001*fee χ := by
    rw [chiTermP,hc χ (Finset.ne_of_mem_erase h)]
    change chiTerm x 32 q 2+Real.exp (32/√x/2)*(1+(32/√x)^2/32)*fee χ ≤ _
    exact add_le_add hterm (mul_le_mul_of_nonneg_right scale (hnn χ))
  have b:=sum_le_sum one
  rw [sum_add_distrib,sum_const,←mul_sum,show F.card=K from hK,nsmul_eq_mul] at b
  exact b.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤1.001)))
end BoxesNineteen
end
