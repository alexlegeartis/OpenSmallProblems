import BorsukSevenThinRectData
import BorsukSevenThickCoverage
open OSP.Borsuk.ThickCertificate (rowH)
namespace OSP.Borsuk.ThinCertificate

def rowJ : Fin 14 → ℚ := ![686500000/1000000000,686770000/1000000000,687190000/1000000000,687610000/1000000000,688200000/1000000000,688940000/1000000000,689620000/1000000000,691040000/1000000000,692400000/1000000000,693750000/1000000000,696440000/1000000000,699060000/1000000000,701660000/1000000000,703130000/1000000000]
def rowC : Fin 14 → ℚ := ![60500000/1000000000,81700000/1000000000,105600000/1000000000,125100000/1000000000,146800000/1000000000,169900000/1000000000,190000000/1000000000,224400000/1000000000,253700000/1000000000,279600000/1000000000,323900000/1000000000,361600000/1000000000,394400000/1000000000,412300000/1000000000]
def hBreaks (b : Fin 14) : Fin 5 → ℚ := ![0,3/100,45/1000,55/1000,rowH b]
def tBreaks (b : Fin 14) : Fin 6 → ℚ := ![-rowJ b,-58/100,-4/10,-2/10,0,rowC b]
def rectAt (b : Fin 14) (h : Fin 4) (t : Fin 5) : ThinRect :=
  thinRects[20*b.val+5*h.val+t.val]'(by
    have len : thinRects.length=280 := by decide +kernel
    omega)

theorem rect_member (b : Fin 14) (h : Fin 4) (t : Fin 5) : rectAt b h t ∈ thinRects := by
  unfold rectAt
  exact List.getElem_mem _

def rectAlignment (b : Fin 14) (h : Fin 4) (t : Fin 5) : Bool :=
  let r := rectAt b h t
  decide (r.hLo=hBreaks b h.castSucc ∧ r.hHi=hBreaks b h.succ ∧
    r.tLo=tBreaks b t.castSucc ∧ r.tHi=tBreaks b t.succ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem all_rectAlignment :
    (List.finRange 14).all (fun b=>(List.finRange 4).all (fun h=>(List.finRange 5).all (rectAlignment b h)))=true :=
  by decide +kernel

theorem rect_select (b : Fin 14) {h t : ℝ}
    (h0 : 0≤h) (hH : h≤(rowH b:ℝ))
    (ht : -(rowJ b:ℝ)≤t) (ht' : t≤(rowC b:ℝ)) :
    ∃ i j, (rectAt b i j).covers h t := by
  have hs : ∃ i : Fin 4, (hBreaks b i.castSucc:ℝ)≤h ∧ h≤(hBreaks b i.succ:ℝ) := by
    by_cases h1:h≤3/100
    · refine ⟨0,by simpa [hBreaks] using h0,?_⟩
      change h≤((3/100:ℚ):ℝ)
      push_cast
      exact h1
    by_cases h2:h≤45/1000
    · refine ⟨1,?_,?_⟩
      · change ((3/100:ℚ):ℝ)≤h
        push_cast
        exact (lt_of_not_ge h1).le
      · change h≤((45/1000:ℚ):ℝ)
        push_cast
        exact h2
    by_cases h3:h≤55/1000
    · refine ⟨2,?_,?_⟩
      · change ((45/1000:ℚ):ℝ)≤h
        push_cast
        exact (lt_of_not_ge h2).le
      · change h≤((55/1000:ℚ):ℝ)
        push_cast
        exact h3
    · refine ⟨3,?_,?_⟩
      · change ((55/1000:ℚ):ℝ)≤h
        push_cast
        exact (lt_of_not_ge h3).le
      · simpa [hBreaks] using hH
  have ts : ∃ i : Fin 5, (tBreaks b i.castSucc:ℝ)≤t ∧ t≤(tBreaks b i.succ:ℝ) := by
    by_cases t1:t≤-58/100
    · refine ⟨0,by simpa [tBreaks] using ht,?_⟩
      change t≤((-58/100:ℚ):ℝ)
      push_cast
      exact t1
    by_cases t2:t≤-4/10
    · refine ⟨1,?_,?_⟩
      · change ((-58/100:ℚ):ℝ)≤t
        push_cast
        exact (lt_of_not_ge t1).le
      · change t≤((-4/10:ℚ):ℝ)
        push_cast
        exact t2
    by_cases t3:t≤-2/10
    · refine ⟨2,?_,?_⟩
      · change ((-4/10:ℚ):ℝ)≤t
        push_cast
        exact (lt_of_not_ge t2).le
      · change t≤((-2/10:ℚ):ℝ)
        push_cast
        exact t3
    by_cases t4:t≤0
    · refine ⟨3,?_,by simpa [tBreaks] using t4⟩
      change ((-2/10:ℚ):ℝ)≤t
      push_cast
      exact (lt_of_not_ge t3).le
    · exact ⟨4,by simpa [tBreaks] using (lt_of_not_ge t4).le,by simpa [tBreaks] using ht'⟩
  obtain ⟨i,hi,hi'⟩ := hs
  obtain ⟨j,hj,hj'⟩ := ts
  have ha := List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp all_rectAlignment b (List.mem_finRange b)) i (List.mem_finRange i))
    j (List.mem_finRange j)
  simp only [rectAlignment,decide_eq_true_eq] at ha
  refine ⟨i,j,?_⟩
  unfold ThinRect.covers
  rw [ha.1,ha.2.1,ha.2.2.1,ha.2.2.2]
  exact ⟨hi,hi',hj,hj'⟩

#print axioms all_rectAlignment
#print axioms rect_select
end OSP.Borsuk.ThinCertificate
