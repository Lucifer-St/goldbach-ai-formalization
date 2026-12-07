import Zero19Rows
import RootsNineteen

namespace Zeros19
open Complex LowHeightCert20 LowHeightCert16
noncomputable def height (k : Fin 18) : ℝ := ![0,2,2,3/2,2,0,1,1,2,1,2,1,1,0,2,3/2,2,2] k

theorem safe_values {m : ℕ} [NeZero m] (hm : m = 19) (χ : DirichletCharacter ℂ m)
    (ne : χ ≠ 1) (k : Fin 18) (e : χ (2 : ZMod m) = RootsNineteen.v k)
    (pos : 0 < height k) (t : ℝ) (ht : |t| ≤ height k) :
    DirichletCharacter.LFunction χ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
  subst m
  fin_cases k
  · norm_num [height] at pos
  · have row : RootsNineteen.table 1 = Zero19Row1.tab := by decide
    have bound := RootsNineteen.binds (k := 1) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row1.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 2 = Zero19Row2.tab := by decide
    have bound := RootsNineteen.binds (k := 2) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row2.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 3 = Zero19Row3.tab := by decide
    have bound := RootsNineteen.binds (k := 3) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1500000) 1500000 Zero19Row3.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 4 = Zero19Row4.tab := by decide
    have bound := RootsNineteen.binds (k := 4) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row4.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · norm_num [height] at pos
  · have row : RootsNineteen.table 6 = Zero19Row6.tab := by decide
    have bound := RootsNineteen.binds (k := 6) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row6.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 7 = Zero19Row7.tab := by decide
    have bound := RootsNineteen.binds (k := 7) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row7.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 8 = Zero19Row8.tab := by decide
    have bound := RootsNineteen.binds (k := 8) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row8.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 9 = Zero19Row9.tab := by decide
    have bound := RootsNineteen.binds (k := 9) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row9.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 10 = Zero19Row10.tab := by decide
    have bound := RootsNineteen.binds (k := 10) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row10.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 11 = Zero19Row11.tab := by decide
    have bound := RootsNineteen.binds (k := 11) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row11.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 12 = Zero19Row12.tab := by decide
    have bound := RootsNineteen.binds (k := 12) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1000000) 1000000 Zero19Row12.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · norm_num [height] at pos
  · have row : RootsNineteen.table 14 = Zero19Row14.tab := by decide
    have bound := RootsNineteen.binds (k := 14) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row14.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 15 = Zero19Row15.tab := by decide
    have bound := RootsNineteen.binds (k := 15) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-1500000) 1500000 Zero19Row15.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 16 = Zero19Row16.tab := by decide
    have bound := RootsNineteen.binds (k := 16) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row16.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]
  · have row : RootsNineteen.table 17 = Zero19Row17.tab := by decide
    have bound := RootsNineteen.binds (k := 17) e
    rw [row] at bound
    apply LFunction_ne_zero_of_certCheckBoxes20 ne _ bound _ (-2000000) 2000000 Zero19Row17.checked t
    all_goals norm_num [height, SR] at ht ⊢ <;> linarith [(abs_le.mp ht).1, (abs_le.mp ht).2]

#print axioms safe_values
end Zeros19
