import Init

/-! A finite, exact form of the rank-at-most-three Lee-residue obstruction
in the OpenSmallProblems Ewald-to-Nill reduction. -/
namespace OSP.EwaldNillLee

private theorem nodup_image {α β : Type} (f : α → β)
    (hf : ∀ a b, f a = f b → a = b) (l : List α) (h : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      exact h.1 (hf b a he ▸ hb)
    · exact ih h.2

theorem finite_injection_surjective {n : Nat} (f : Fin n → Fin n)
    (hf : ∀ a b, f a = f b → a = b) (y : Fin n) : ∃ x, f x = y := by
  classical
  by_cases h : ∃ x, f x = y
  · exact h
  exfalso
  let l := (List.finRange n).map f
  have hn : (y :: l).Nodup := by
    rw [List.nodup_cons]
    constructor
    · intro hm
      obtain ⟨x,_,hx⟩ := List.mem_map.mp hm
      exact h ⟨x,hx⟩
    · exact nodup_image f hf _ (List.nodup_finRange n)
  have hsub : (y :: l) ⊆ List.finRange n := by
    intro x _
    exact List.mem_finRange x
  have hl := List.Nodup.length_le_of_subset hn hsub
  simp [l] at hl
  omega

def dist (D r : Nat) : Nat := min r (D-r)

def subMod (D a b : Nat) : Nat := if b ≤ a then a-b else D+a-b
def twiceMod (D a : Nat) : Nat := if 2*a < D then 2*a else 2*a-D

structure QuotientTable (D : Nat) where
  zero : Fin D
  residues : Fin D → Fin 3 → Fin D
  zero_coords : ∀ i, (residues zero i).val = 0
  sub : Fin D → Fin D → Fin D
  sub_zero : ∀ h k, sub h k = zero → h = k
  sub_coords : ∀ h k i, (residues (sub h k) i).val =
    subMod D (residues h i).val (residues k i).val
  twice : Fin D → Fin D
  twice_coords : ∀ h i, (residues (twice h) i).val = twiceMod D (residues h i).val

def lee (q : QuotientTable D) (h : Fin D) : Nat :=
  dist D (q.residues h 0).val + dist D (q.residues h 1).val + dist D (q.residues h 2).val

def Strict (q : QuotientTable D) : Prop := ∀ h, h ≠ q.zero → D < lee q h

private theorem dist_half (D r : Nat) : 2*dist D r ≤ D := by
  unfold dist
  by_cases h : r ≤ D-r
  · rw [Nat.min_eq_left h]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

private theorem short_if_zero (q : QuotientTable D) (h : Fin D) (i : Fin 3)
    (hz : (q.residues h i).val = 0) : lee q h ≤ D := by
  have h0 := dist_half D (q.residues h 0).val
  have h1 := dist_half D (q.residues h 1).val
  have h2 := dist_half D (q.residues h 2).val
  have casesI : i=0 ∨ i=1 ∨ i=2 := by
    have hi := i.isLt
    have hvals : i.val = 0 ∨ i.val=1 ∨ i.val=2 := by omega
    rcases hvals with h|h|h
    · exact Or.inl (Fin.eq_of_val_eq h)
    · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
    · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))
  unfold lee
  rcases casesI with rfl|rfl|rfl <;> simp [hz,dist] at * <;> omega

private theorem projection_injective (q : QuotientTable D) (hq : Strict q) (i : Fin 3)
    (h k : Fin D) (he : q.residues h i = q.residues k i) : h = k := by
  have h0 := q.sub_coords h k i
  rw [he] at h0
  have hz : (q.residues (q.sub h k) i).val = 0 := by simpa [subMod] using h0
  apply q.sub_zero h k
  by_cases hn : q.sub h k = q.zero
  · exact hn
  exfalso
  have hsmall := short_if_zero q (q.sub h k) i hz
  have hbig := hq (q.sub h k) hn
  omega

/-- No subgroup of index at least three can have every nonzero Lee sum > D. -/
theorem index_at_most_two (q : QuotientTable D) (hq : Strict q) : D ≤ 2 := by
  by_cases hh : D ≤ 2
  · exact hh
  exfalso
  have hd : 2 < D := by omega
  obtain ⟨h, hfin⟩ := finite_injection_surjective (fun h => q.residues h 0)
    (projection_injective q hq 0) ⟨1, by omega⟩
  have h0 : (q.residues h 0).val = 1 := congrArg Fin.val hfin
  have hn : h ≠ q.zero := by
    intro he
    rw [he,q.zero_coords] at h0
    omega
  have hdouble : (q.residues (q.twice h) 0).val = 2 := by
    rw [q.twice_coords, h0, twiceMod]
    simp [hd]
  have ht : q.twice h ≠ q.zero := by
    intro he
    rw [he,q.zero_coords] at hdouble
    omega
  have nohalf (i : Fin 3) : 2*(q.residues h i).val ≠ D := by
    intro he
    have hz : (q.residues (q.twice h) i).val = 0 := by rw [q.twice_coords,twiceMod,he]; simp
    have hl := short_if_zero q (q.twice h) i hz
    have hu := hq (q.twice h) ht
    omega
  have strong (i : Fin 3) : 2*dist D (q.residues h i).val < D := by
    have hne := nohalf i
    unfold dist
    by_cases he : (q.residues h i).val ≤ D - (q.residues h i).val
    · rw [Nat.min_eq_left he]; omega
    · rw [Nat.min_eq_right (by omega)]; omega
  have hd0 : dist D (q.residues h 0).val = 1 := by rw [h0,dist,Nat.min_eq_left (by omega)]
  have hu := hq h hn
  unfold lee at hu
  rw [hd0] at hu
  have h1 := strong 1
  have h2 := strong 2
  omega

/-- Ranks one and two use zero-padding in the three-coordinate table. -/
theorem index_one_if_missing_coordinate (q : QuotientTable D) (hq : Strict q)
    (i : Fin 3) (hi : ∀ h, (q.residues h i).val = 0) : D = 1 := by
  have hz := q.zero.isLt
  have hmax := index_at_most_two q hq
  by_cases hh : D = 1
  · exact hh
  exfalso
  have h2 : D = 2 := by omega
  let g : Fin D := if q.zero.val = 0 then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hg : g ≠ q.zero := by
    intro he
    have hval := congrArg Fin.val he
    simp only [g] at hval
    split at hval <;> simp_all
  have hsmall := short_if_zero q g i (hi g)
  have hbig := hq g hg
  omega

/-- In the only rank-three exception, all three numerators are exactly one. -/
theorem index_two_pattern (q : QuotientTable 2) (hq : Strict q) (h : Fin 2)
    (hn : h ≠ q.zero) (i : Fin 3) : (q.residues h i).val = 1 := by
  have hlt := (q.residues h i).isLt
  by_cases hh : (q.residues h i).val = 1
  · exact hh
  exfalso
  have hz : (q.residues h i).val = 0 := by omega
  have hl := short_if_zero q h i hz
  have hu := hq h hn
  omega

#print axioms finite_injection_surjective
#print axioms index_at_most_two
#print axioms index_one_if_missing_coordinate
#print axioms index_two_pattern
structure Z3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def coord (v : Z3) (i : Fin 3) : Int := if i=0 then v.x else if i=1 then v.y else v.z

def det (a b c : Z3) : Int :=
  a.x * (b.y*c.z-b.z*c.y) - a.y * (b.x*c.z-b.z*c.x) + a.z * (b.x*c.y-b.y*c.x)

def axes (D : Nat) (i : Fin 3) : Z3 := if i=0 then ⟨D,0,0⟩ else if i=1 then ⟨0,D,0⟩ else ⟨0,0,D⟩

def swapIndex (D : Nat) (w : Z3) (i : Fin 3) : Nat :=
  if i=0 then (det w (axes D 1) (axes D 2)).natAbs
  else if i=1 then (det (axes D 0) w (axes D 2)).natAbs
  else (det (axes D 0) (axes D 1) w).natAbs

private theorem fin3_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have hi := i.isLt
  have hvals : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases hvals with h|h|h
  · exact Or.inl (Fin.eq_of_val_eq h)
  · exact Or.inr (Or.inl (Fin.eq_of_val_eq h))
  · exact Or.inr (Or.inr (Fin.eq_of_val_eq h))

theorem swap_index_formula (D : Nat) (w : Z3) (i : Fin 3) :
    swapIndex D w i = D*D*(coord w i).natAbs := by
  rcases fin3_cases i with rfl|rfl|rfl
  all_goals simp [swapIndex,axes,coord,det,Int.natAbs_mul]
  all_goals grind

def centerCoord (D r : Nat) : Int := if r ≤ D-r then (r : Int) else (r : Int) - (D : Int)

theorem centered_absolute (D r : Nat) (hr : r < D) :
    (centerCoord D r).natAbs = dist D r := by
  unfold centerCoord dist
  by_cases hh : r ≤ D-r
  · simp [hh,Nat.min_eq_left]
  · rw [if_neg hh, Nat.min_eq_right (by omega)]
    omega

def centerVec (q : QuotientTable D) (h : Fin D) : Z3 :=
  ⟨centerCoord D (q.residues h 0).val,
   centerCoord D (q.residues h 1).val,
   centerCoord D (q.residues h 2).val⟩

def size1 (w : Z3) : Nat := w.x.natAbs+w.y.natAbs+w.z.natAbs

theorem center_size (q : QuotientTable D) (h : Fin D) : size1 (centerVec q h) = lee q h := by
  unfold size1 centerVec lee
  rw [centered_absolute D _ (q.residues h 0).isLt,
    centered_absolute D _ (q.residues h 1).isLt,
    centered_absolute D _ (q.residues h 2).isLt]

private theorem positive_coordinate (q : QuotientTable D) (h : Fin D) (hh : h ≠ q.zero)
    (hinj : ∀ h, (∀ i, (q.residues h i).val = 0) → h = q.zero) :
    ∃ i, 0 < (coord (centerVec q h) i).natAbs ∧ (coord (centerVec q h) i).natAbs < D := by
  have hn : ∃ i, (q.residues h i).val ≠ 0 := by
    classical
    by_cases hex : ∃ i, (q.residues h i).val ≠ 0
    · exact hex
    exfalso
    apply hh (hinj h _)
    intro i
    by_cases hi : (q.residues h i).val = 0
    · exact hi
    exact False.elim (hex ⟨i,hi⟩)
  obtain ⟨i,hi⟩ := hn
  have hlt := (q.residues h i).isLt
  refine ⟨i,?_⟩
  have hc : (coord (centerVec q h) i).natAbs = dist D (q.residues h i).val := by
    rcases fin3_cases i with rfl|rfl|rfl <;>
      simpa [centerVec,coord] using centered_absolute D _ hlt
  rw [hc]
  unfold dist
  by_cases hmin : (q.residues h i).val ≤ D-(q.residues h i).val
  · rw [Nat.min_eq_left hmin]; omega
  · rw [Nat.min_eq_right (by omega)]; omega

/-- The geometric interface: centered lifts are lattice vectors, and the centered
crosspolytope provides the radius-D l1 ball in D-scaled frame coordinates. -/
structure MinimalFrame (q : QuotientTable D) where
  lattice : Z3 → Prop
  admissible : Z3 → Prop
  zero_detect : ∀ h, (∀ i, (q.residues h i).val = 0) → h = q.zero
  centered_in_lattice : ∀ h, lattice (centerVec q h)
  crosspolytope : ∀ w, lattice w → size1 w ≤ D → admissible w
  swap_minimal : ∀ w i, admissible w → 0 < swapIndex D w i → D*D*D ≤ swapIndex D w i

theorem minimum_forces_strict {q : QuotientTable D} (m : MinimalFrame q) : Strict q := by
  intro h hh
  by_cases hw : D < lee q h
  · exact hw
  exfalso
  have hball : size1 (centerVec q h) ≤ D := by rw [center_size]; omega
  have hadm := m.crosspolytope _ (m.centered_in_lattice h) hball
  obtain ⟨i,hp,hl⟩ := positive_coordinate q h hh m.zero_detect
  have hd : 0 < D := by omega
  have hdprod := Nat.mul_pos hd hd
  have hs : 0 < swapIndex D (centerVec q h) i := by
    rw [swap_index_formula]; exact Nat.mul_pos hdprod hp
  have hm := m.swap_minimal _ _ hadm hs
  rw [swap_index_formula] at hm
  exact (Nat.not_lt_of_ge hm) (Nat.mul_lt_mul_of_pos_left hl hdprod)

#print axioms swap_index_formula
#print axioms centered_absolute
#print axioms minimum_forces_strict

def signedOne (a : Int) : Int := if a < 0 then -1 else 1

def repairedPoint (u : Z3) : Z3 := ⟨signedOne u.x,signedOne u.y,signedOne u.z⟩

def signedAxis (i : Fin 3) (a : Int) : Z3 :=
  if i=0 then ⟨2*signedOne a,0,0⟩ else if i=1 then ⟨0,2*signedOne a,0⟩ else ⟨0,0,2*signedOne a⟩

private theorem signedOne_residue_two (a : Int) : signedOne a % 2 = 1 := by
  unfold signedOne
  split <;> decide

private theorem signedOne_size (a : Int) : (signedOne a).natAbs = 1 := by
  unfold signedOne
  split <;> decide

private theorem combine_coordinate (A a : Int) :
    (2*A)*signedOne a = 2*a+(A-(a.natAbs : Int))*(2*signedOne a) := by
  unfold signedOne
  split <;> grind

/-- A mixing certificate scaled to integer weights; the weight left over is
assigned to the origin. No hypothesis on how large the odd coordinates may be. -/
theorem exact_repair_weights (u : Z3) (hx : u.x ≠ 0) (hy : u.y ≠ 0) (hz : u.z ≠ 0) :
    ∃ N a b c : Int, 0 < N ∧ 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 2+a+b+c ≤ N ∧
      (∀ i, N * coord (repairedPoint u) i =
        2*coord u i + a*coord (signedAxis 0 u.x) i +
        b*coord (signedAxis 1 u.y) i + c*coord (signedAxis 2 u.z) i) := by
  let X : Int := u.x.natAbs
  let Y : Int := u.y.natAbs
  let Z : Int := u.z.natAbs
  let A : Int := max X (max Y Z)
  have xp : 1 ≤ X := by dsimp [X]; omega
  have yp : 1 ≤ Y := by dsimp [Y]; omega
  have zp : 1 ≤ Z := by dsimp [Z]; omega
  have xm : X ≤ A := by dsimp [A]; omega
  have ym : Y ≤ A := by dsimp [A]; omega
  have zm : Z ≤ A := by dsimp [A]; omega
  have hm : A = X ∨ A = Y ∨ A = Z := by
    unfold A
    by_cases h0 : max Y Z ≤ X
    · rw [Int.max_eq_left h0]; exact Or.inl rfl
    rw [Int.max_eq_right (by omega : X ≤ max Y Z)]
    by_cases h1 : Z ≤ Y
    · rw [Int.max_eq_left h1]; exact Or.inr (Or.inl rfl)
    rw [Int.max_eq_right (by omega : Y ≤ Z)]; exact Or.inr (Or.inr rfl)
  have hw : 2+(A-X)+(A-Y)+(A-Z) ≤ 2*A := by
    rcases hm with h|h|h <;> omega
  refine ⟨2*A,A-X,A-Y,A-Z,by omega,by omega,by omega,by omega,hw,?_⟩
  intro i
  rcases fin3_cases i with rfl|rfl|rfl
  · simpa [coord,repairedPoint,signedAxis,X] using combine_coordinate A u.x
  · simpa [coord,repairedPoint,signedAxis,Y] using combine_coordinate A u.y
  · simpa [coord,repairedPoint,signedAxis,Z] using combine_coordinate A u.z

/-- The extra geometry needed at index two: lattice periodicity, an admissible
outside coset from generation, signed basis axes, and convex closure applied to
four points and the origin. Coefficients are rational weights after division by N. -/
structure IndexTwoGeometry (q : QuotientTable 2) (m : MinimalFrame q) : Prop where
  periodic : ∀ w v, m.lattice w → (∀ i, coord w i % 2 = coord v i % 2) → m.lattice v
  outside : ∃ u, m.admissible u ∧ ∃ h, h ≠ q.zero ∧
    (∀ i, coord u i % 2 = ((q.residues h i).val : Int))
  signed_axes : ∀ i a, m.admissible (signedAxis i a)
  convex : ∀ (w u v1 v2 v3 : Z3) (N A B C : Int),
    m.lattice w → m.admissible u → m.admissible v1 → m.admissible v2 → m.admissible v3 →
    0 < N → 0 ≤ A → 0 ≤ B → 0 ≤ C → 2+A+B+C ≤ N →
    (∀ i, N * coord w i = 2*coord u i + A*coord v1 i + B*coord v2 i + C*coord v3 i) →
    m.admissible w

/-- The half-integral residue does not survive an outside admissible vector. -/
theorem index_two_repaired (q : QuotientTable 2) (m : MinimalFrame q)
    (g : IndexTwoGeometry q m) : False := by
  have hstrict := minimum_forces_strict m
  obtain ⟨u,hu,h,hh,hres⟩ := g.outside
  have ones (i : Fin 3) : (q.residues h i).val = 1 := index_two_pattern q hstrict h hh i
  have nonzero (i : Fin 3) : coord u i ≠ 0 := by
    have h1 := hres i
    rw [ones i] at h1
    omega
  have hcx : centerVec q h = ⟨1,1,1⟩ := by
    unfold centerVec
    rw [ones 0,ones 1,ones 2]
    decide +kernel
  have hlatt : m.lattice (repairedPoint u) := by
    apply g.periodic (centerVec q h) _ (m.centered_in_lattice h)
    intro i
    rw [hcx]
    rcases fin3_cases i with rfl|rfl|rfl <;>
      simp [coord,repairedPoint,signedOne_residue_two] <;> decide
  obtain ⟨N,A,B,C,hN,hA,hB,hC,hW,hEq⟩ := exact_repair_weights u
    (by simpa [coord] using nonzero 0) (by simpa [coord] using nonzero 1)
    (by simpa [coord] using nonzero 2)
  have hw := g.convex _ u _ _ _ N A B C hlatt hu (g.signed_axes 0 u.x)
    (g.signed_axes 1 u.y) (g.signed_axes 2 u.z) hN hA hB hC hW hEq
  have hdet : swapIndex 2 (repairedPoint u) 0 = 4 := by
    rw [swap_index_formula]
    simp [coord,repairedPoint,signedOne_size]
  have hm := m.swap_minimal _ 0 hw (by rw [hdet]; decide)
  omega

def repairAtTwo {D : Nat} (q : QuotientTable D) (m : MinimalFrame q) (e : D = 2) : Prop := by
  subst D
  exact IndexTwoGeometry q m

/-- Coordinate-model instantiation of the rank-three basis lemma. -/
theorem minimal_index_one {D : Nat} (q : QuotientTable D) (m : MinimalFrame q)
    (repair : ∀ e : D = 2, repairAtTwo q m e) : D = 1 := by
  have hD : 0 < D := by have z := q.zero.isLt; omega
  have hbound := index_at_most_two q (minimum_forces_strict m)
  by_cases h : D=2
  · subst D
    exact False.elim (index_two_repaired q m (repair rfl))
  · omega

/-- The lower-rank conclusion only needs the zero-padded quotient table, not
an outside-vector or convex-repair hypothesis. -/
theorem minimal_index_one_padded {D : Nat} (q : QuotientTable D) (m : MinimalFrame q)
    (i : Fin 3) (hi : ∀ h, (q.residues h i).val = 0) : D = 1 :=
  index_one_if_missing_coordinate q (minimum_forces_strict m) i hi

#print axioms exact_repair_weights
#print axioms index_two_repaired
#print axioms minimal_index_one
#print axioms minimal_index_one_padded

/-- A single private facet block of the suspension, on signed lattice points. -/
def blockFeasible (r : Nat) (base : Int) (y : List Int) : Prop :=
  y.length = r ∧ (∀ x ∈ y, -1 ≤ x ∧ x ≤ 1) ∧ -1 ≤ base+y.sum ∧ base+y.sum ≤ 1

private theorem block_sum_bounds (y : List Int) (h : ∀ t ∈ y, -1 ≤ t ∧ t ≤ 1) :
    -(y.length : Int) ≤ y.sum ∧ y.sum ≤ (y.length : Int) := by
  induction y with
  | nil => decide
  | cons a t ih =>
    have a_bounds := h a (by simp)
    have t_bounds := ih (by intro b hb; exact h b (by simp [hb]))
    simp at *
    omega

/-- All sums in the integer interval [-r,r] are actually attained with r
entries from {-1,0,1}; this is a constructive list witness. -/
theorem every_block_sum (r : Nat) (s : Int) (hl : -(r : Int) ≤ s) (hu : s ≤ (r : Int)) :
    ∃ y : List Int, y.length = r ∧ (∀ x ∈ y, -1 ≤ x ∧ x ≤ 1) ∧ y.sum = s := by
  let k : Nat := s.natAbs
  have hk : k ≤ r := by dsimp [k]; omega
  let t : Int := signedOne s
  let y := List.replicate k t ++ List.replicate (r-k) (0 : Int)
  refine ⟨y,by simp [y]; omega,?_,?_⟩
  · intro x hx
    simp only [y,List.mem_append] at hx
    rcases hx with hx|hx
    · have he : x=t := (List.mem_replicate.mp hx).2
      subst x
      dsimp [t,signedOne]
      split <;> decide
    · have he : x=0 := (List.mem_replicate.mp hx).2
      subst x
      decide
  · simp [y,t,k,signedOne]
    split <;> omega

/-- The exact symmetric-integer projection criterion for one block. -/
theorem suspension_block_iff (r : Nat) (base : Int) :
    (∃ y, blockFeasible r base y) ↔ -(r : Int)-1 ≤ base ∧ base ≤ (r : Int)+1 := by
  constructor
  · rintro ⟨y,hlen,hy,hl,hu⟩
    have hb := block_sum_bounds y hy
    rw [hlen] at hb
    omega
  · intro hb
    let s : Int := if base < -(r : Int) then (r : Int)
      else if (r : Int) < base then -(r : Int) else -base
    have ss : -(r : Int) ≤ s ∧ s ≤ (r : Int) ∧ -1 ≤ base+s ∧ base+s ≤ 1 := by
      dsimp [s]
      split
      · omega
      · split <;> omega
    obtain ⟨y,h1,h2,h3⟩ := every_block_sum r s ss.1 ss.2.1
    exact ⟨y,h1,h2,by rw [h3]; exact ss.2.2.1,by rw [h3]; exact ss.2.2.2⟩

/-- Simultaneous projection for any finite family of facets, including
zero-variable blocks. The base dot products are supplied as exact integers. -/
theorem suspension_symmetric_projection (n : Nat) (r : Fin n → Nat) (base : Fin n → Int) :
    (∃ y : Fin n → List Int, ∀ i, blockFeasible (r i) (base i) (y i)) ↔
      ∀ i, -((r i : Nat) : Int)-1 ≤ base i ∧ base i ≤ ((r i : Nat) : Int)+1 := by
  constructor
  · rintro ⟨y,hy⟩ i
    exact (suspension_block_iff _ _).mp ⟨y i,hy i⟩
  · intro h
    have hh i := (suspension_block_iff (r i) (base i)).mpr (h i)
    exact ⟨fun i => Classical.choose (hh i),fun i => Classical.choose_spec (hh i)⟩

#print axioms every_block_sum
#print axioms suspension_symmetric_projection

end OSP.EwaldNillLee
