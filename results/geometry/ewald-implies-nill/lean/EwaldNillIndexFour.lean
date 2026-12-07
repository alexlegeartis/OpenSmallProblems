import Init

namespace OSP.EwaldNillIndexFour

def mag (x : Int) : Int := if x < 0 then -x else x

/-- Two antipodal coset representatives on the 4B-scaled line. -/
theorem opposite_representatives (B x : Int) (hB : 0 < B) :
    ∃ j k : Int,
      mag (x - B * (1+4*j)) + mag (x - B * (3+4*k)) = 2*B := by
  let r := (x-B) % (4*B)
  let q := (x-B) / (4*B)
  have hm : 0 < 4*B := by omega
  have h0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have h4 : r < 4*B := Int.emod_lt_of_pos _ hm
  have hx : x-B = r+(4*B)*q := by
    have he : r = x-B-(4*B)*q := by
      dsimp [r,q]
      rw [Int.emod_def]
    omega
  have hq : x - B*(1+4*q) = r := by
    have eq : B*(1+4*q) = B+(4*B)*q := by grind only
    omega
  have hk : x - B*(3+4*q) = r-2*B := by
    have eq : B*(3+4*q) = 3*B+(4*B)*q := by grind only
    omega
  by_cases low : r ≤ 2*B
  · refine ⟨q,q,?_⟩
    rw [hq,hk]
    unfold mag
    split <;> split <;> omega
  · refine ⟨q+1,q,?_⟩
    have hq' : x-B*(1+4*(q+1))=r-4*B := by
      have eq : B*(1+4*(q+1)) = B+(4*B)*q+4*B := by grind only
      omega
    rw [hq',hk]
    unfold mag
    split <;> split <;> omega

theorem twice_error_even (x q : Int) (hx : x % 2 = 1) (m : Int) (hm : m % 2 = 1) :
    mag (x-3*(m+4*q)) % 2 = 0 := by
  unfold mag
  split <;> omega

/-- The normalized generator (1,1,1,2)/4, after reflecting the three quarter
coordinates according to their signs. Numerators x,y,z are odd, and B/2
is the last coordinate of the positive outside vector. At time 1/B an
actual odd-coset lattice point has anchor 1/2 and fits the crosspolytope
budget. All displayed costs are multiplied by 4*B. -/
theorem index_four_hull_cost (B x y z : Int) (hB : 3 ≤ B)
    (hx : x % 2 = 1) (hy : y % 2 = 1) (hz : z % 2 = 1) :
    ∃ m j k l : Int, (m = 1 ∨ m = 3) ∧
      4 + mag (x - B*(m+4*j)) + mag (y - B*(m+4*k)) +
          mag (z - B*(m+4*l)) ≤ 4*B := by
  have hp : 0 < B := by omega
  obtain ⟨jx,kx,Sx⟩ := opposite_representatives B x hp
  obtain ⟨jy,ky,Sy⟩ := opposite_representatives B y hp
  obtain ⟨jz,kz,Sz⟩ := opposite_representatives B z hp
  by_cases h : B = 3
  · subst B
    have h1 := twice_error_even x jx hx 1 (by decide)
    have h2 := twice_error_even y jy hy 1 (by decide)
    have h3 := twice_error_even z jz hz 1 (by decide)
    have h4 := twice_error_even x kx hx 3 (by decide)
    have h5 := twice_error_even y ky hy 3 (by decide)
    have h6 := twice_error_even z kz hz 3 (by decide)
    by_cases ok : 4 + mag (x - 3*(1+4*jx)) + mag (y - 3*(1+4*jy)) + mag (z - 3*(1+4*jz)) ≤ 12
    · exact ⟨1,jx,jy,jz,Or.inl rfl,ok⟩
    · exact ⟨3,kx,ky,kz,Or.inr rfl,by omega⟩
  · by_cases ok : 4 + mag (x - B*(1+4*jx)) + mag (y - B*(1+4*jy)) + mag (z - B*(1+4*jz)) ≤ 4*B
    · exact ⟨1,jx,jy,jz,Or.inl rfl,ok⟩
    · exact ⟨3,kx,ky,kz,Or.inr rfl,by omega⟩

#print axioms opposite_representatives
#print axioms index_four_hull_cost
end OSP.EwaldNillIndexFour
