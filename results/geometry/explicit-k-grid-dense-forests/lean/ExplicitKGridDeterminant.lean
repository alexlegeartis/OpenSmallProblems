import Init

namespace OSP.ExplicitKGridDeterminant

/-- Only the standard algebraic facts used from the residue field and its
polynomial ring. Degrees mean natural degrees, zero having degree zero. -/
structure ResidueOps (F P : Type) where
  z : F
  mul : F → F → F
  sub : F → F → F
  norm : F → F
  mulAssoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mulComm : ∀ a b, mul a b = mul b a
  cancel : ∀ {a b c}, a ≠ z → mul a b = mul a c → b=c
  subZero : ∀ a, sub a a=z
  zero : P
  diff : P → P → P
  normPoly : P → P
  shift : P → P
  deg : P → Nat
  eval : P → F → F
  evalNorm : ∀ A x, eval (normPoly A) x = norm (eval A x)
  evalShift : ∀ A x, eval (shift A) x = mul x (eval A x)
  evalDiff : ∀ A B x, eval (diff A B) x = sub (eval A x) (eval B x)
  diffZero : ∀ {A B}, diff A B=zero → A=B
  normZero : ∀ A, normPoly A = zero ↔ A=zero
  shiftZero : ∀ A, shift A = zero ↔ A=zero
  degNorm : ∀ A, A ≠ zero → deg (normPoly A) = 2*deg A
  degShift : ∀ A, A ≠ zero → deg (shift A) = deg A+1
  degDiff : ∀ A B, deg (diff A B) ≤ max (deg A) (deg B)
  degZero : deg zero = 0
  normMul : ∀ a b, norm (mul a b) = mul (norm a) (norm b)
  rootBound : ∀ {k} (roots : Fin k → F) (D : P),
    (∀ i j, roots i = roots j → i=j) →
    (∀ i, eval D (roots i)=z) → D ≠ zero → k ≤ deg D

/-- Primitivity ensures that neither reduced Gaussian coordinate row is zero.
The norm relation used by the determinant is derived without division, from
X=(2j)g and Y=2 conjugate(g), rather than assuming row-level norm equality. -/
theorem from_reduced_row {F P : Type} (T : ResidueOps F P)
    (j2 twoJ two g cg : F)
    (scalarNorm : T.norm twoJ = T.mul j2 (T.norm two)) (conjNorm : T.norm g = T.norm cg) :
    T.norm (T.mul twoJ g) = T.mul j2 (T.norm (T.mul two cg)) := by
  rw [T.normMul, T.normMul, scalarNorm, conjNorm, T.mulAssoc]

/-- Taking field norms of the homogeneous kernel relation at one row. No
value of B is divided out, even when it vanishes at this root. -/
theorem root_from_row {F P : Type} (T : ResidueOps F P)
    (x X Y : F) (A B : P) (hY : T.norm Y ≠ T.z)
    (hN : T.norm X = T.mul x (T.norm Y))
    (hr : T.mul Y (T.eval A x) = T.mul X (T.eval B x)) :
    T.eval (T.diff (T.normPoly A) (T.shift (T.normPoly B))) x = T.z := by
  have hn := congrArg T.norm hr
  rw [T.normMul, T.normMul, hN, T.mulComm x (T.norm Y), T.mulAssoc] at hn
  have hv := T.cancel hY hn
  rw [T.evalDiff, T.evalNorm, T.evalShift, T.evalNorm, hv]
  exact T.subZero _

theorem parity_obstruction {F P : Type} (T : ResidueOps F P)
    (A B : P) (nontriv : A ≠ T.zero ∨ B ≠ T.zero) :
    T.diff (T.normPoly A) (T.shift (T.normPoly B)) ≠ T.zero := by
  intro hd
  have he := T.diffZero hd
  have hA : A ≠ T.zero := by
    intro ha
    have hn := (T.normZero A).mpr ha
    have hs : T.shift (T.normPoly B) = T.zero := he.symm.trans hn
    have hb := (T.normZero B).mp ((T.shiftZero _).mp hs)
    exact nontriv.elim (fun h => h ha) (fun h => h hb)
  have hB : B ≠ T.zero := by
    intro hb
    have hs := (T.shiftZero _).mpr ((T.normZero B).mpr hb)
    exact hA ((T.normZero A).mp (he.trans hs))
  have hBn : T.normPoly B ≠ T.zero := fun hz => hB ((T.normZero B).mp hz)
  have hh := congrArg T.deg he
  rw [T.degNorm A hA, T.degShift _ hBn, T.degNorm B hB] at hh
  omega

theorem degree_bound {F P : Type} (T : ResidueOps F P) (A B : P)
    (k r s : Nat) (hsum : r+s+2=k) (hsr : s≤r) (hrs : r≤s+1)
    (ha : T.deg A ≤ r) (hb : T.deg B ≤ s) :
    T.deg (T.diff (T.normPoly A) (T.shift (T.normPoly B))) < k := by
  have h1 : T.deg (T.normPoly A) ≤ 2*r := by
    by_cases hz : A=T.zero
    · rw [(T.normZero A).mpr hz, T.degZero]; omega
    · rw [T.degNorm A hz]; omega
  have h2 : T.deg (T.shift (T.normPoly B)) ≤ 2*s+1 := by
    by_cases hz : B=T.zero
    · rw [(T.shiftZero _).mpr ((T.normZero B).mpr hz), T.degZero]; omega
    · have hnon : T.normPoly B ≠ T.zero := fun h => hz ((T.normZero B).mp h)
      rw [T.degShift _ hnon,T.degNorm B hz]; omega
  have h3 := T.degDiff (T.normPoly A) (T.shift (T.normPoly B))
  have hm : max (T.deg (T.normPoly A)) (T.deg (T.shift (T.normPoly B))) < k := by
    by_cases hh : T.deg (T.normPoly A) ≤ T.deg (T.shift (T.normPoly B))
    · rw [Nat.max_eq_right hh]; omega
    · rw [Nat.max_eq_left (by omega)]; omega
  omega

/-- The central all-k null-vector obstruction, instantiated at the explicit
reduced rows (2j)g and 2 conjugate(g) and points j². -/
theorem no_null_polynomials {F P : Type} (T : ResidueOps F P)
    (k r s : Nat) (hsum : r+s+2=k) (hsr : s≤r) (hrs : r≤s+1)
    (x twoJ g cg : Fin k → F) (two : F)
    (distinct : ∀ i j, x i=x j → i=j)
    (scalarNorm : ∀ j, T.norm (twoJ j) = T.mul (x j) (T.norm two))
    (conjNorm : ∀ j, T.norm (g j) = T.norm (cg j))
    (hY : ∀ j, T.norm (T.mul two (cg j)) ≠ T.z) :
    ¬ ∃ A B : P, (A ≠ T.zero ∨ B ≠ T.zero) ∧ T.deg A ≤ r ∧ T.deg B ≤ s ∧
      (∀ j, T.mul (T.mul two (cg j)) (T.eval A (x j)) =
        T.mul (T.mul (twoJ j) (g j)) (T.eval B (x j))) := by
  intro he
  obtain ⟨A,B,hn,ha,hb,hr⟩ := he
  let D := T.diff (T.normPoly A) (T.shift (T.normPoly B))
  have hrts : ∀ j, T.eval D (x j)=T.z := fun j =>
    root_from_row T _ _ _ A B (hY j)
      (from_reduced_row T _ _ _ _ _ (scalarNorm j) (conjNorm j)) (hr j)
  have hl := T.rootBound x D distinct hrts (parity_obstruction T A B hn)
  have hu : T.deg D<k := degree_bound T A B k r s hsum hsr hrs ha hb
  exact (Nat.not_lt_of_ge hl) hu

/-- Lifting finite-field nonsingularity to an integral determinant needs only
zero preservation and the usual singularity-to-polynomial-null-vector bridge. -/
theorem transfer_nonzero {R F P : Type} (T : ResidueOps F P)
    (zeroR : R) (reduce : R → F) (reduceZero : reduce zeroR=T.z) (det : R)
    (k r s : Nat) (hsum : r+s+2=k) (hsr : s≤r) (hrs : r≤s+1)
    (x twoJ g cg : Fin k → F) (two : F)
    (distinct : ∀ i j, x i=x j → i=j)
    (scalarNorm : ∀ j, T.norm (twoJ j) = T.mul (x j) (T.norm two))
    (conjNorm : ∀ j, T.norm (g j) = T.norm (cg j))
    (hY : ∀ j, T.norm (T.mul two (cg j)) ≠ T.z)
    (singular : reduce det=T.z →
      ∃ A B : P, (A ≠ T.zero ∨ B ≠ T.zero) ∧ T.deg A ≤ r ∧ T.deg B ≤ s ∧
        (∀ j, T.mul (T.mul two (cg j)) (T.eval A (x j)) =
          T.mul (T.mul (twoJ j) (g j)) (T.eval B (x j)))) : det≠zeroR := by
  intro eq
  have hred : reduce det=T.z := eq ▸ reduceZero
  exact no_null_polynomials T k r s hsum hsr hrs x twoJ g cg two
    distinct scalarNorm conjNorm hY (singular hred)

/-- Both real rank-deficiency exponents sum to k−1, in either parity. -/
theorem deficiency_arithmetic (k r s : Nat) (hsum : r+s+2=k)
    (hsr : s≤r) (hrs : r≤s+1) :
    (s+1)+(k-(max r (s+1)+1))=k-1 ∧
    (k-(s+1))+(k-(k-(max r (s+1)+1)))=k+1 := by
  rw [Nat.max_eq_right hrs]
  omega

/-- Integral coordinates for a+bS+ci+dSi. -/
structure Biquad where
  a : Int
  b : Int
  c : Int
  d : Int

def mulB (D : Int) (u v : Biquad) : Biquad :=
  ⟨u.a*v.a+D*(u.b*v.b)-u.c*v.c-D*(u.d*v.d),
   u.a*v.b+u.b*v.a-u.c*v.d-u.d*v.c,
   u.a*v.c+u.c*v.a+D*(u.b*v.d+u.d*v.b),
   u.a*v.d+u.d*v.a+u.b*v.c+u.c*v.b⟩

/-- Substituting S=i=I and I²=-1. The result is in integer coordinates
before taking residues modulo p. -/
def reduceCoords (u : Biquad) : Int × Int := (u.a-u.d, u.b+u.c)

def mulGaussian (u v : Int × Int) : Int × Int :=
  (u.1*v.1-u.2*v.2, u.1*v.2+u.2*v.1)

theorem reduction_multiplicative_mod_p (p : Int) (u v : Biquad) :
    let raw := reduceCoords (mulB (p-1) u v)
    let prod := mulGaussian (reduceCoords u) (reduceCoords v)
    (p ∣ (raw.1-prod.1)) ∧ (p ∣ (raw.2-prod.2)) := by
  dsimp [reduceCoords,mulB,mulGaussian]
  constructor
  · refine ⟨u.b*v.b-u.d*v.d,?_⟩
    grind
  · refine ⟨u.b*v.d+u.d*v.b,?_⟩
    grind

def gridNormal (j : Int) : Biquad := ⟨j+1,0,0,1-j⟩
def gridNormalConj (j : Int) : Biquad := ⟨j+1,0,0,j-1⟩

theorem explicit_grid_normals (j : Int) :
    reduceCoords (gridNormal j)=(2*j,0) ∧ reduceCoords (gridNormalConj j)=(2,0) := by
  constructor <;> apply Prod.ext <;> simp [reduceCoords,gridNormal,gridNormalConj] <;> omega

theorem small_multiple_zero (p a : Int) (hp : 0<p) (hl : -p<a) (hu : a<p)
    (ha : p∣a) : a=0 := by
  obtain ⟨z,hz⟩ := ha
  by_cases h : z=0
  · simp [hz,h]
  · by_cases hs : 0<z
    · have hh := Int.mul_le_mul_of_nonneg_left (show 1≤z by omega) (show 0≤p by omega)
      rw [Int.mul_one] at hh
      omega
    · have hh := Int.mul_le_mul_of_nonneg_left (show z≤ -1 by omega) (show 0≤p by omega)
      rw [Int.mul_neg,Int.mul_one] at hh
      omega

/-- Distinct j² modulo p for integer indices in [1,k] and 2k<p.
The input is the ordinary prime divisibility property, not distinctness. -/
theorem grid_square_nodes_distinct (p k i j : Int) (hk : 2*k<p)
    (hi : 1≤i ∧ i≤k) (hj : 1≤j ∧ j≤k)
    (prime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b)
    (equalResidue : p∣(i*i-j*j)) : i=j := by
  have hf : (i-j)*(i+j)=i*i-j*j := by grind
  have hh : p∣(i-j)*(i+j) := hf ▸ equalResidue
  rcases prime _ _ hh with h|h
  · have hz := small_multiple_zero p (i-j) (by omega) (by omega) (by omega) h
    omega
  · have hz := small_multiple_zero p (i+j) (by omega) (by omega) (by omega) h
    omega

/-- A Bezout pair for a primitive normal cannot disappear on reduction. -/
theorem primitive_survives (p m n a b : Int) (hp : 1<p) (bezout : a*m+b*n=1) :
    ¬ ((p∣m) ∧ (p∣n)) := by
  rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
  have h : p∣(1:Int) := by
    refine ⟨a*u+b*v,?_⟩
    rw [←bezout,hu,hv]
    grind
  have hh := small_multiple_zero p 1 (by omega) (by omega) hp h
  omega

def gaussianNorm (u : Int × Int) : Int := u.1*u.1+u.2*u.2

theorem exact_reduced_row_norm_relation (j m n : Int) :
    gaussianNorm (mulGaussian (reduceCoords (gridNormal j)) (m,n)) =
      (j*j)*gaussianNorm (mulGaussian (reduceCoords (gridNormalConj j)) (m,-n)) := by
  rw [(explicit_grid_normals j).1,(explicit_grid_normals j).2]
  simp [gaussianNorm,mulGaussian]
  grind

#print axioms OSP.ExplicitKGridDeterminant.primitive_survives
#print axioms OSP.ExplicitKGridDeterminant.exact_reduced_row_norm_relation
#print axioms OSP.ExplicitKGridDeterminant.reduction_multiplicative_mod_p
#print axioms OSP.ExplicitKGridDeterminant.grid_square_nodes_distinct
#print axioms OSP.ExplicitKGridDeterminant.no_null_polynomials
#print axioms OSP.ExplicitKGridDeterminant.transfer_nonzero
#print axioms OSP.ExplicitKGridDeterminant.deficiency_arithmetic

end OSP.ExplicitKGridDeterminant
