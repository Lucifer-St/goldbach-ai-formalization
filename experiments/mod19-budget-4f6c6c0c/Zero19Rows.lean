import Zero19Row8

namespace Zero19Row1
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(939693,342020),(-173648,-984808),(766044,642788),(766044,-642788),(173648,-984808),(-500000,866025),(500000,866025),(-939693,342020),(939693,-342020),(-500000,-866025),(500000,-866025),(-173648,984808),(-766044,642788),(-766044,-642788),(173648,984808),(-939693,-342020),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,2),(-1000000,-500000,19,2),(-500000,0,19,2),(0,500000,19,2),(500000,1000000,19,2),(1000000,1500000,19,4),(1500000,2000000,19,8)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 8 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row1
#print axioms Zero19Row1.checked

namespace Zero19Row2
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(766044,642788),(-939693,342020),(173648,984808),(173648,-984808),(-939693,-342020),(-500000,-866025),(-500000,866025),(766044,-642788),(766044,-642788),(-500000,866025),(-500000,-866025),(-939693,-342020),(173648,-984808),(173648,984808),(-939693,342020),(766044,642788),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,4),(-1000000,-500000,19,4),(-500000,0,19,5),(0,500000,19,5),(500000,1000000,19,4),(1000000,1500000,19,2),(1500000,2000000,19,2)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 2 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row2
#print axioms Zero19Row2.checked

namespace Zero19Row3
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(500000,866025),(500000,866025),(-500000,866025),(-500000,-866025),(-500000,866025),(1000000,0),(-1000000,0),(-500000,866025),(500000,-866025),(1000000,0),(-1000000,0),(500000,-866025),(500000,866025),(500000,-866025),(-500000,-866025),(-500000,-866025),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1500000,-1000000,19,16),(-1000000,-500000,19,4),(-500000,0,19,4),(0,500000,19,2),(500000,1000000,19,2),(1000000,1500000,19,2)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1500000) (-1000000) 19 19 16 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-500000) (0) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (0) (500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (500000) (1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1500000) 1500000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5] <;> decide +kernel
end Zero19Row3
#print axioms Zero19Row3.checked

namespace Zero19Row4
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(173648,984808),(766044,-642788),(-939693,342020),(-939693,-342020),(766044,642788),(-500000,866025),(-500000,-866025),(173648,-984808),(173648,-984808),(-500000,-866025),(-500000,866025),(766044,642788),(-939693,-342020),(-939693,342020),(766044,-642788),(173648,984808),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,4),(-1500000,-1000000,19,4),(-1000000,-500000,19,4),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,4),(1000000,1500000,19,2),(1500000,2000000,19,2)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 2 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row4
#print axioms Zero19Row4.checked

namespace Zero19Row6
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-500000,866025),(-500000,866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(1000000,0),(1000000,0),(-500000,-866025),(-500000,-866025),(1000000,0),(1000000,0),(-500000,-866025),(-500000,866025),(-500000,-866025),(-500000,866025),(-500000,866025),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,10),(-500000,0,19,10),(0,500000,19,10),(500000,1000000,19,5)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 10 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 10 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 10 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 5 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row6
#print axioms Zero19Row6.checked

namespace Zero19Row7
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-766044,642788),(939693,342020),(173648,-984808),(173648,984808),(-939693,342020),(-500000,866025),(500000,866025),(766044,642788),(-766044,-642788),(-500000,-866025),(500000,-866025),(939693,-342020),(-173648,-984808),(-173648,984808),(-939693,-342020),(766044,-642788),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,8),(-500000,0,19,4),(0,500000,19,4),(500000,1000000,19,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row7
#print axioms Zero19Row7.checked

namespace Zero19Row9
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-1000000,0),(-1000000,0),(1000000,0),(1000000,0),(1000000,0),(1000000,0),(-1000000,0),(1000000,0),(-1000000,0),(1000000,0),(-1000000,0),(-1000000,0),(-1000000,0),(-1000000,0),(1000000,0),(1000000,0),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,8),(-500000,0,19,5),(0,500000,19,5),(500000,1000000,19,8)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row9
#print axioms Zero19Row9.checked

namespace Zero19Row10
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-939693,-342020),(173648,984808),(766044,642788),(766044,-642788),(173648,-984808),(-500000,866025),(-500000,-866025),(-939693,342020),(-939693,342020),(-500000,-866025),(-500000,866025),(173648,-984808),(766044,-642788),(766044,642788),(173648,984808),(-939693,-342020),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1875000,57,20),(-1875000,-1750000,57,20),(-1750000,-1625000,57,20),(-1625000,-1500000,57,20),(-1500000,-1000000,19,8),(-1000000,-500000,19,8),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,8),(1000000,1500000,19,4),(1500000,2000000,19,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1875000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1875000) (-1750000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1750000) (-1625000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-1625000) (-1500000) 19 57 20 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (-1500000) (-1000000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (-1000000) (-500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile8 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile9 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile10 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7,tile8,tile9,tile10] <;> decide +kernel
end Zero19Row10
#print axioms Zero19Row10.checked

namespace Zero19Row11
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-766044,-642788),(939693,-342020),(173648,984808),(173648,-984808),(-939693,-342020),(-500000,-866025),(500000,-866025),(766044,-642788),(-766044,642788),(-500000,866025),(500000,866025),(939693,342020),(-173648,984808),(-173648,-984808),(-939693,342020),(766044,642788),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,4),(-500000,0,19,4),(0,500000,19,4),(500000,1000000,19,8)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 8 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row11
#print axioms Zero19Row11.checked

namespace Zero19Row12
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(-500000,-866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(-500000,866025),(1000000,0),(1000000,0),(-500000,866025),(-500000,866025),(1000000,0),(1000000,0),(-500000,866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(-500000,-866025),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1000000,-500000,19,5),(-500000,0,19,10),(0,500000,19,10),(500000,1000000,19,10)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1000000) (-500000) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-500000) (0) 19 19 10 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (0) (500000) 19 19 10 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (500000) (1000000) 19 19 10 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1000000) 1000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3] <;> decide +kernel
end Zero19Row12
#print axioms Zero19Row12.checked

namespace Zero19Row14
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(173648,-984808),(766044,642788),(-939693,-342020),(-939693,342020),(766044,-642788),(-500000,-866025),(-500000,866025),(173648,984808),(173648,984808),(-500000,866025),(-500000,-866025),(766044,-642788),(-939693,342020),(-939693,-342020),(766044,642788),(173648,-984808),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,2),(-1500000,-1000000,19,2),(-1000000,-500000,19,4),(-500000,0,19,8),(0,500000,19,8),(500000,1000000,19,4),(1000000,1500000,19,4),(1500000,2000000,19,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row14
#print axioms Zero19Row14.checked

namespace Zero19Row15
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(500000,-866025),(500000,-866025),(-500000,-866025),(-500000,866025),(-500000,-866025),(1000000,0),(-1000000,0),(-500000,-866025),(500000,866025),(1000000,0),(-1000000,0),(500000,866025),(500000,-866025),(500000,866025),(-500000,866025),(-500000,866025),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-1500000,-1000000,19,2),(-1000000,-500000,19,2),(-500000,0,19,2),(0,500000,19,4),(500000,1000000,19,4),(1000000,1500000,19,16)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1000000) (-500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-500000) (0) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (0) (500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (1000000) (1500000) 19 19 16 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-1500000) 1500000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5] <;> decide +kernel
end Zero19Row15
#print axioms Zero19Row15.checked

namespace Zero19Row16
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(766044,-642788),(-939693,-342020),(173648,-984808),(173648,984808),(-939693,342020),(-500000,866025),(-500000,-866025),(766044,642788),(766044,642788),(-500000,-866025),(-500000,866025),(-939693,342020),(173648,984808),(173648,-984808),(-939693,-342020),(766044,-642788),(1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,2),(-1500000,-1000000,19,2),(-1000000,-500000,19,4),(-500000,0,19,5),(0,500000,19,5),(500000,1000000,19,4),(1000000,1500000,19,4),(1500000,2000000,19,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 5 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row16
#print axioms Zero19Row16.checked

namespace Zero19Row17
open LowHeightCert20 LowHeightCert16
def tab : List (ℤ × ℤ) := [(0,0),(1000000,0),(939693,-342020),(-173648,984808),(766044,-642788),(766044,642788),(173648,984808),(-500000,-866025),(500000,-866025),(-939693,-342020),(939693,342020),(-500000,866025),(500000,866025),(-173648,-984808),(-766044,-642788),(-766044,642788),(173648,-984808),(-939693,342020),(-1000000,0)]
def boxes : List (ℤ × ℤ × ℕ × ℕ) := [(-2000000,-1500000,19,8),(-1500000,-1000000,19,4),(-1000000,-500000,19,2),(-500000,0,19,2),(0,500000,19,2),(500000,1000000,19,2),(1000000,1500000,19,2),(1500000,2000000,19,4)]
set_option maxRecDepth 40000
set_option maxHeartbeats 0
private theorem tile0 : certCheckBox20 (-2000000) (-1500000) 19 19 8 tab = true :=
  by decide +kernel
private theorem tile1 : certCheckBox20 (-1500000) (-1000000) 19 19 4 tab = true :=
  by decide +kernel
private theorem tile2 : certCheckBox20 (-1000000) (-500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile3 : certCheckBox20 (-500000) (0) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile4 : certCheckBox20 (0) (500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile5 : certCheckBox20 (500000) (1000000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile6 : certCheckBox20 (1000000) (1500000) 19 19 2 tab = true :=
  by decide +kernel
private theorem tile7 : certCheckBox20 (1500000) (2000000) 19 19 4 tab = true :=
  by decide +kernel
theorem checked : certCheckBoxes20 19 tab (-2000000) 2000000 boxes = true := by
  simp only [boxes, certCheckBoxes20, tile0,tile1,tile2,tile3,tile4,tile5,tile6,tile7] <;> decide +kernel
end Zero19Row17
#print axioms Zero19Row17.checked
