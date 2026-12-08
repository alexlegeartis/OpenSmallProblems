import CylinderBody
namespace OSP.Cylinder
noncomputable section

def frameDot (x y : V) : ℝ := ∑ i, x i * y i

theorem exists_orthonormal_frame (u : V) (hu : frameDot u u = 1) :
    ∃ a b : V, frameDot a a = 1 ∧ frameDot b b = 1 ∧
      frameDot u a = 0 ∧ frameDot u b = 0 ∧ frameDot a b = 0 := by
  let x := u 0
  let y := u 1
  let z := u 2
  have hnorm : x^2 + y^2 + z^2 = 1 := by
    simp only [frameDot, Fin.sum_univ_three] at hu
    dsimp [x,y,z]
    nlinarith only [hu]
  by_cases h0 : x^2+y^2 = 0
  · have hx : x = 0 := by nlinarith [sq_nonneg y]
    have hy : y = 0 := by nlinarith [sq_nonneg x]
    refine ⟨![1,0,0], ![0,1,0], ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [frameDot, Fin.sum_univ_three, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← show x = u 0 from rfl,
        ← show y = u 1 from rfl, hx, hy]
  · let r := Real.sqrt (x^2+y^2)
    have hpos : 0 < r := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have hr : r^2 = x^2+y^2 := Real.sq_sqrt (by positivity)
    have hri : (1/r)*r = 1 := by field_simp
    have hri2 : r^2 * (1/r)^2 = 1 := by field_simp
    let k := 1/r
    have hki : k*r=1 := hri
    have hki2 : r^2*k^2=1 := hri2
    let a : V := ![-y*k, x*k, 0]
    let b : V := ![-z*x*k, -z*y*k, r]
    refine ⟨a,b,?_,?_,?_,?_,?_⟩
    · calc
        _ = (x^2+y^2)*k^2 := by simp [a,frameDot,Fin.sum_univ_three]; ring
        _ = 1 := by rw [← hr]; exact hki2
    · calc
        _ = z^2*((x^2+y^2)*k^2) + r^2 := by simp [b,frameDot,Fin.sum_univ_three]; ring
        _ = 1 := by rw [← hr,hki2,mul_one,hr]; linarith only [hnorm]
    · simp only [a,frameDot,Fin.sum_univ_three, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← show x = u 0 from rfl,
        ← show y = u 1 from rfl, ← show z = u 2 from rfl]
      ring
    · calc
        _ = z*(r-(x^2+y^2)*k) := by
          simp only [b,frameDot,Fin.sum_univ_three, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ← show x = u 0 from rfl,
            ← show y = u 1 from rfl, ← show z = u 2 from rfl]
          ring
        _ = 0 := by rw [← hr,show r^2*k=r*(k*r) by ring,hki,mul_one,sub_self,mul_zero]
    · simp [a,b,frameDot,Fin.sum_univ_three]; ring

#print axioms exists_orthonormal_frame
end
end OSP.Cylinder
