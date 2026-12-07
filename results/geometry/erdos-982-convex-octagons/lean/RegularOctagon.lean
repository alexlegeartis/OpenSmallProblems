import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace OSP.Octagon

def regVertex (a : ℝ) (i : Fin 8) : ℝ × ℝ :=
  match i.val with
  | 0 => (1,0)
  | 1 => (a,a)
  | 2 => (0,1)
  | 3 => (-a,a)
  | 4 => (-1,0)
  | 5 => (-a,-a)
  | 6 => (0,-1)
  | _ => (a,-a)

def sqDist (u v : ℝ × ℝ) : ℝ :=
  (u.1-v.1)^2+(u.2-v.2)^2

def dot₂ (u v : ℝ × ℝ) : ℝ := u.1*v.1+u.2*v.2

theorem regNorm (a : ℝ) (h : a^2 = 1/2) (i : Fin 8) :
    dot₂ (regVertex a i) (regVertex a i)=1 := by
  fin_cases i <;> norm_num [regVertex,dot₂] <;> nlinarith

theorem regAllDistances (a : ℝ) (h : a^2 = 1/2) (i j : Fin 8) (hne : i≠j) :
    sqDist (regVertex a i) (regVertex a j) ∈ ({2-2*a,2,2+2*a,4} : Set ℝ) := by
  fin_cases i <;> fin_cases j <;> first | contradiction |
    (simp only [regVertex,sqDist,Set.mem_insert_iff,Set.mem_singleton_iff]
     norm_num <;> first | assumption | exact Or.inl (by nlinarith) | exact Or.inr (Or.inl (by nlinarith)) |
       exact Or.inr (Or.inr (Or.inl (by nlinarith))) | exact Or.inr (Or.inr (Or.inr (by nlinarith))))

theorem regAttains (a : ℝ) (h : a^2 = 1/2) (i : Fin 8) :
    ∀ r ∈ ({2-2*a,2,2+2*a,4} : Set ℝ),
    ∃ j : Fin 8, j≠i ∧ sqDist (regVertex a i) (regVertex a j)=r := by
  intro r hr
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hr
  rcases hr with rfl | rfl | rfl | rfl
  · fin_cases i
    · exact ⟨1,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨2,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨3,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨4,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨5,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨6,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨7,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨0,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
  · fin_cases i
    · exact ⟨2,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨3,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨4,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨5,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨6,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨7,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨0,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨1,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
  · fin_cases i
    · exact ⟨3,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨4,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨5,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨6,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨7,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨0,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨1,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨2,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
  · fin_cases i
    · exact ⟨4,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨5,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨6,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨7,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨0,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨1,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨2,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩
    · exact ⟨3,by decide,by norm_num [regVertex,sqDist] <;> nlinarith⟩

theorem regularOctagonExact :
    let a := Real.sqrt 2/2
    let p := regVertex a
    ((∀ i j : Fin 8, i≠j → dot₂ (p i) (p j)<dot₂ (p i) (p i)) ∧
    (2-2*a < 2 ∧ (2:ℝ)<2+2*a ∧ 2+2*a<4) ∧
    (∀ i : Fin 8, {r | ∃ j : Fin 8, j≠i ∧ sqDist (p i) (p j)=r} =
      ({2-2*a,2,2+2*a,4} : Set ℝ))) := by
  dsimp only
  let a := Real.sqrt 2/2
  have sq : a^2=1/2 := by dsimp [a]; nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  have ha : 0<a := by dsimp [a]; positivity
  have ha1 : a<1 := by nlinarith
  refine ⟨?_,⟨by change 2-2*a<2; linarith,by change (2:ℝ)<2+2*a; linarith,by change 2+2*a<4; linarith⟩,?_⟩
  · intro i j hij
    have hi := regNorm a sq i
    have hj := regNorm a sq j
    have hs : 0 < sqDist (regVertex a i) (regVertex a j) := by
      have h := regAllDistances a sq i j hij
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h | h | h | h <;> linarith
    simp only [sqDist,dot₂] at hs hi hj ⊢
    nlinarith
  · intro i
    ext r
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact regAllDistances a sq i j hj.symm
    · exact regAttains a sq i r

#print axioms regularOctagonExact
end OSP.Octagon
