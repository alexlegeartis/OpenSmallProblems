import AcuteSixCover
open scoped BigOperators
namespace OSP.Borsuk

def rowsEightToTwenty : List (ℕ×ℕ) :=
  [(8,79),(9,145),(10,275),(11,533),(12,1047),(13,1937),(14,3433),
   (15,6085),(16,11233),(17,20737),(18,39457),(19,75077),(20,145769)]

theorem borsuk_rows_eight_to_twenty (H : LassakInput) :
    ∀ row ∈ rowsEightToTwenty, BorsukUpper row.1 row.2 := by
  intro row hr
  by_cases h : row ∈ verifiedRows
  · exact borsuk_rows_ge_seven H row h
  have hh : row = (13,1937) ∨ row = (14,3433) := by
    simp [rowsEightToTwenty] at hr
    simp [verifiedRows] at h
    tauto
  rcases hh with rfl|rfl
  · exact closed_acute_borsuk H (closed_acute_product block_six block_six)
  · exact closed_acute_borsuk H (closed_acute_product block_six (block_ge_seven (m:=7) le_rfl))

#print axioms borsuk_rows_eight_to_twenty
#print axioms strict_against_old
end OSP.Borsuk
