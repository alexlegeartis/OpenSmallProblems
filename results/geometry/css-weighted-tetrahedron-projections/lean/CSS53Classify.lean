import CSS53PlaneAlgebra
namespace OSP.CSS53
open scoped BigOperators

inductive Enough (a b c d : Plane) : Prop
  | ab : Anti a b → Enough a b c d
  | ac : Anti a c → Enough a b c d
  | ad : Anti a d → Enough a b c d
  | bc : Anti b c → Enough a b c d
  | bd : Anti b d → Enough a b c d
  | acd : PosTri a c d → Enough a b c d
  | bcd : PosTri b c d → Enough a b c d
  | abc : LongOK a b c → Enough a b c d
  | abd : LongOK a b d → Enough a b c d

lemma dependent_nonzero_short (a b c d : Plane) (ha : a≠0)
    (hc : cross a b=0) (hs : a+b+c+d=0)
    (hspan : Submodule.span ℝ (Set.range (![a,b,c,d] : Fin 4→Plane))=⊤) :
    Anti a b ∨ PosTri a c d := by
  obtain ⟨r,hr⟩ := cross_parallel a b ha hc
  by_cases hn : r<0
  · exact Or.inl ⟨-r,by linarith,ha,by simpa using hr⟩
  have h1 : (1+r)•a+c+d=0 := by
    rw [hr] at hs
    rw [add_smul,one_smul]
    exact hs
  right
  refine ⟨?_,1+r,1,1,by linarith,by norm_num,by norm_num,by simpa using h1⟩
  intro h
  have hd : cross a d=0 := by
    have H := congrArg (cross a) h1
    simp only [cross_add_r,cross_smul_r,cross_self,h,mul_zero,add_zero,zero_add] at H
    simpa [cross] using H
  obtain ⟨i,hi⟩ := cross_nonzero_of_span _ hspan a ha
  fin_cases i <;> simp [cross_self,hc,h,hd] at hi

lemma two_zero_shorts_impossible (c d : Plane) (hs : c+d=0)
    (hspan : Submodule.span ℝ (Set.range (![0,0,c,d] : Fin 4→Plane))=⊤) : False := by
  by_cases hc : c=0
  · have hd : d=0 := by simpa [hc] using hs
    obtain ⟨i,hi⟩ := cross_nonzero_of_span _ hspan (1,0) (by intro h; simpa using congrArg Prod.fst h)
    fin_cases i <;> simp [hc,hd,cross] at hi
  · obtain ⟨i,hi⟩ := cross_nonzero_of_span _ hspan c hc
    have hd : cross c d=0 := by
      have H := congrArg (cross c) hs
      rw [cross_add_r,cross_self,zero_add] at H
      simpa [cross] using H
    have hzero : cross c 0=0 := by simp [cross]
    fin_cases i <;> simp [cross_self,hd,hzero] at hi

lemma two_negative_candidate (a b c d : Plane) (hAB : cross a b≠0) (u v : ℝ)
    (hc : c=u•a+v•b) (hd : d=(-1-u)•a+(-1-v)•b)
    (hneg : (u≤0 ∧ v≤0) ∨ (-1-u≤0 ∧ -1-v≤0)) :
    Enough a b c d := by
  by_cases hsum : u+v≤ -1
  · have hp : u≤0 ∧ v≤0 := by
      rcases hneg with h | h
      · exact h
      · constructor <;> linarith only [h.1,h.2,hsum]
    rcases long_direction a b c hAB u v hp.1 hp.2 hsum hc with h|h|h
    · exact .ac h
    · exact .bc h
    · exact .abc h
  · have hp : -1-u≤0 ∧ -1-v≤0 := by
      rcases hneg with h|h
      · constructor <;> linarith only [hsum,h.1,h.2]
      · exact h
    rcases long_direction a b d hAB (-1-u) (-1-v) hp.1 hp.2 (by linarith only [hsum]) hd with h|h|h
    · exact .ad h
    · exact .bd h
    · exact .abd h

lemma opp_quadrant_pos_triangle (a b c d : Plane) (hAB : cross a b≠0) (u v : ℝ)
    (hc : c=u•a+v•b) (hd : d=(-1-u)•a+(-1-v)•b)
    (hu : 0<u) (hv : v< -1) : PosTri a c d := by
  refine ⟨?_,u-v,-1-v,-v,by linarith,by linarith,by linarith,?_⟩
  · rw [hc,cross_add_r,cross_smul_r,cross_smul_r,cross_self,mul_zero,zero_add]
    exact mul_ne_zero (by linarith) hAB
  · rw [hc,hd]
    ext <;> simp [smul_eq_mul] <;> ring

theorem classify (a b c d : Plane) (hs : a+b+c+d=0)
    (hspan : Submodule.span ℝ (Set.range (![a,b,c,d] : Fin 4→Plane))=⊤) :
    Enough a b c d := by
  by_cases hAB : cross a b=0
  · by_cases ha : a=0
    · by_cases hb : b=0
      · subst a; subst b
        exact (two_zero_shorts_impossible c d (by simpa using hs) hspan).elim
      · subst a
        have hspan' : Submodule.span ℝ (Set.range (![b,0,c,d] : Fin 4→Plane))=⊤ := by
          have hr : Set.range (![b,0,c,d] : Fin 4→Plane) = Set.range (![0,b,c,d] : Fin 4→Plane) := by
            ext x
            constructor <;> rintro ⟨i,rfl⟩ <;> fin_cases i
            · exact ⟨1,rfl⟩
            · exact ⟨0,rfl⟩
            · exact ⟨2,rfl⟩
            · exact ⟨3,rfl⟩
            · exact ⟨1,rfl⟩
            · exact ⟨0,rfl⟩
            · exact ⟨2,rfl⟩
            · exact ⟨3,rfl⟩
          rwa [hr]
        rcases dependent_nonzero_short b 0 c d hb (by simp [cross]) (by simpa using hs) hspan' with h|h
        · exact (.ab (anti_swap h))
        · exact .bcd h
    · rcases dependent_nonzero_short a b c d ha hAB hs hspan with h|h
      · exact .ab h
      · exact .acd h
  · let u := cross c b/cross a b
    let v := cross a c/cross a b
    have hc : c=u•a+v•b := cross_coords a b c hAB
    have hd : d=(-1-u)•a+(-1-v)•b := by
      rw [hc] at hs
      have h₁ := congrArg Prod.fst hs
      have h₂ := congrArg Prod.snd hs
      ext <;> simp [smul_eq_mul] at * <;> linarith
    by_cases hneg : (u≤0 ∧ v≤0) ∨ (-1-u≤0 ∧ -1-v≤0)
    · exact two_negative_candidate a b c d hAB u v hc hd hneg
    · have hcases : (0<u ∧ v< -1) ∨ (0<v ∧ u< -1) := by
        obtain ⟨hneg1,hneg2⟩ := not_or.mp hneg
        have h1 : 0<u ∨ 0<v := by simpa only [not_le] using (not_and_or.mp hneg1)
        have h2 : -1-u>0 ∨ -1-v>0 := by simpa only [not_le] using (not_and_or.mp hneg2)
        rcases h1 with h1|h1 <;> rcases h2 with h2|h2
        · linarith
        · exact Or.inl ⟨h1,by linarith⟩
        · exact Or.inr ⟨h1,by linarith⟩
        · linarith
      rcases hcases with h|h
      · exact .acd (opp_quadrant_pos_triangle a b c d hAB u v hc hd h.1 h.2)
      · exact .bcd (opp_quadrant_pos_triangle b a c d
          (by rw [cross_neg_swap b a]; exact neg_ne_zero.mpr hAB) v u
          (by simpa [add_comm] using hc) (by simpa [add_comm] using hd) h.1 h.2)

#print axioms classify
end OSP.CSS53
