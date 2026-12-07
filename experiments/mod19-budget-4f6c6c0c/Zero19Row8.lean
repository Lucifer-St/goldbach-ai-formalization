import PublishedChecker20
namespace Zero19Row8
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-939693,342020),(173648,-984808),(766044,-642788),(766044,642788),(173648,984808),(-500000,-866025),(-500000,866025),(-939693,-342020),(-939693,-342020),(-500000,866025),(-500000,-866025),(173648,984808),(766044,642788),(766044,-642788),(173648,-984808),(-939693,342020),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,4),(-1000000,-500000,19,8),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,8),(1000000,1500000,19,8),(1500000,1625000,57,20),(1625000,1750000,57,20),(1750000,1875000,57,20),(1875000,2000000,57,20)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (1625000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile8 : certCheckBox20 (1625000) (1750000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile9 : certCheckBox20 (1750000) (1875000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile10 : certCheckBox20 (1875000) (2000000) 19 57 20 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7,tile8,tile9,tile10] <;> decide +kernel
end Zero19Row8
