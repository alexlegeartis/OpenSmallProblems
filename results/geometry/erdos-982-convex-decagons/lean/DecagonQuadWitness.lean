import DecagonCyclicCaps

namespace OSP.Decagon

noncomputable def lenP (a b : P) : ℝ := Real.sqrt (dsq a b)

theorem dsqNonneg (a b : P) : 0 ≤ dsq a b := by
  simp only [dsq,q,ip,subP]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem lenPSq (a b : P) : lenP a b ^ 2 = dsq a b :=
  Real.sq_sqrt (dsqNonneg _ _)

theorem lenPNonneg (a b : P) : 0 ≤ lenP a b := Real.sqrt_nonneg _

theorem lenPSymm (a b : P) : lenP a b = lenP b a := by
  unfold lenP
  congr 1
  simp only [dsq,q,ip,subP]; ring

theorem strictTriangleOfTurn (a z b : P) (h : turn a z b ≠ 0) :
    lenP a b < lenP a z + lenP z b := by
  let u := subP z a
  let v := subP b z
  let U := lenP a z
  let V := lenP z b
  have hnU : 0 ≤ U := lenPNonneg _ _
  have hnV : 0 ≤ V := lenPNonneg _ _
  have hU : U^2 = q u := by
    rw [show U^2=dsq a z from lenPSq a z]
    simp only [u,dsq,q,ip,subP]; ring
  have hV : V^2 = q v := by
    rw [show V^2=dsq z b from lenPSq z b]
    simp only [v,dsq,q,ip,subP]; ring
  have hdet : area2 u v = turn a z b := by
    simp only [u,v,turn,area2,subP]; ring
  have hh : 0 < area2 u v ^ 2 := sq_pos_of_ne_zero (hdet ▸ h)
  have hcs : ip u v ^ 2 + area2 u v ^ 2 = (U*V)^2 := by
    rw [mul_pow,hU,hV]
    simp only [q,ip,area2]
    ring
  have hs : ip u v < U*V := by
    by_contra! hn
    have he := mul_self_le_mul_self (mul_nonneg hnU hnV) hn
    nlinarith only [he,hh,hcs]
  have hLen : lenP a b ^ 2 = U^2+V^2+2*ip u v := by
    rw [lenPSq,hU,hV]
    simp only [u,v,dsq,q,ip,subP]; ring
  change lenP a b < U+V
  by_contra! hn
  have he := mul_self_le_mul_self (add_nonneg hnU hnV) hn
  nlinarith only [he,hLen,hs]

def blendP (a b : P) (t : ℝ) : P := addP a (scaleP t (subP b a))

theorem blendReverse (a b : P) (t : ℝ) :
    blendP a b t = blendP b a (1-t) := by
  apply Prod.ext <;> simp only [blendP,addP,scaleP,subP] <;> ring

theorem turnBlend (a b c : P) (t : ℝ) :
    turn a (blendP a b t) c = t*turn a b c := by
  simp only [turn,blendP,area2,subP,addP,scaleP]; ring

theorem blendDist (a b : P) (t : ℝ) (ht : 0 ≤ t) :
    lenP a (blendP a b t) = t*lenP a b := by
  have h : dsq a (blendP a b t) = t^2 * dsq a b := by
    simp only [dsq,q,ip,blendP,addP,scaleP,subP]; ring
  unfold lenP
  rw [h,Real.sqrt_mul (sq_nonneg t),Real.sqrt_sq ht]

theorem blendBetween (a b : P) (t : ℝ) (ht : t ∈ Set.Icc 0 1) :
    lenP a (blendP a b t) + lenP b (blendP a b t) = lenP a b := by
  rw [blendDist a b t ht.1]
  conv_lhs => arg 2; rw [blendReverse a b t,blendDist b a (1-t) (sub_nonneg.mpr ht.2),lenPSymm b a]
  ring

theorem diagonalCrossing (a b c d : P) (habc : 0 < turn a b c)
    (habd : 0 < turn a b d) (hacd : 0 < turn a c d)
    (hbcd : 0 < turn b c d) :
    ∃ t s : ℝ, t ∈ Set.Ioo 0 1 ∧ s ∈ Set.Ioo 0 1 ∧ blendP a c t = blendP b d s := by
  let u := subP c a
  let v := subP d b
  let w := subP b a
  let D := area2 u v
  let T := area2 w v
  let S := area2 w u
  have hT : T=turn a b d := by simp only [T,w,v,area2,turn,subP]; ring
  have hS : S=turn a b c := rfl
  have hDT : D-T=turn b c d := by simp only [D,T,u,v,w,area2,turn,subP]; ring
  have hDS : D-S=turn a c d := by simp only [D,S,u,v,w,area2,turn,subP]; ring
  have hD : 0 < D := by linarith
  have tpos : 0 < T/D := div_pos (hT.symm ▸ habd) hD
  have spos : 0 < S/D := div_pos (hS.symm ▸ habc) hD
  have tle : T/D < 1 := (div_lt_iff₀ hD).mpr (by linarith)
  have sle : S/D < 1 := (div_lt_iff₀ hD).mpr (by linarith)
  refine ⟨T/D,S/D,⟨tpos,tle⟩,⟨spos,sle⟩,?_⟩
  have h := areaCoords u v w
  have e1 := congrArg Prod.fst h
  have e2 := congrArg Prod.snd h
  change D*(b.1-a.1)=T*(c.1-a.1)+area2 u w*(d.1-b.1) at e1
  change D*(b.2-a.2)=T*(c.2-a.2)+area2 u w*(d.2-b.2) at e2
  have hs : area2 u w = -S := by simp only [S,area2]; ring
  rw [hs] at e1 e2
  apply Prod.ext
  · change a.1 + T/D*(c.1-a.1) = b.1 + S/D*(d.1-b.1)
    field_simp
    linarith only [e1]
  · change a.2 + T/D*(c.2-a.2) = b.2 + S/D*(d.2-b.2)
    field_simp
    linarith only [e2]

theorem strictConvexQuad (a b c d : P) (habc : 0 < turn a b c)
    (habd : 0 < turn a b d) (hacd : 0 < turn a c d)
    (hbcd : 0 < turn b c d) :
    lenP a b + lenP c d < lenP a c + lenP b d ∧
    lenP a d + lenP b c < lenP a c + lenP b d := by
  obtain ⟨r,s,hr,hs,ec⟩ := diagonalCrossing a b c d habc habd hacd hbcd
  let z := blendP a c r
  have ez : z=blendP b d s := ec
  have er : z=blendP c a (1-r) := blendReverse _ _ _
  have ha : lenP a z + lenP c z = lenP a c := blendBetween a c r ⟨hr.1.le,hr.2.le⟩
  have hb : lenP b z + lenP d z = lenP b d := by
    rw [ez]; exact blendBetween b d s ⟨hs.1.le,hs.2.le⟩
  have hcab : turn c a b = turn a b c := by simp only [turn,area2,subP]; ring
  have hcad : turn c a d = -turn a c d := by simp only [turn,area2,subP]; ring
  have h1 : lenP a b < lenP a z + lenP b z := by
    rw [lenPSymm b z]
    apply strictTriangleOfTurn
    change turn a (blendP a c r) b ≠ 0
    rw [turnBlend,turnSwap a c b]
    exact mul_ne_zero hr.1.ne' (neg_ne_zero.mpr habc.ne')
  have h2 : lenP a d < lenP a z + lenP d z := by
    rw [lenPSymm d z]
    apply strictTriangleOfTurn
    change turn a (blendP a c r) d ≠ 0
    rw [turnBlend]
    exact mul_ne_zero hr.1.ne' hacd.ne'
  have h3 : lenP c b < lenP c z + lenP b z := by
    rw [lenPSymm b z]
    apply strictTriangleOfTurn
    rw [er,turnBlend,hcab]
    exact mul_ne_zero (sub_pos.mpr hr.2).ne' habc.ne'
  have h4 : lenP c d < lenP c z + lenP d z := by
    rw [lenPSymm d z]
    apply strictTriangleOfTurn
    rw [er,turnBlend,hcad]
    exact mul_ne_zero (sub_pos.mpr hr.2).ne' (neg_ne_zero.mpr hacd.ne')
  rw [lenPSymm b c]
  constructor <;> linarith only [ha,hb,h1,h2,h3,h4]

theorem quadOrderCyclic (p : Fin 10 → P) (hp : cyclicConvex p)
    (i j k l : Fin 10) (hij : i < j) (hjk : j < k) (hkl : k < l) :
    lenP (p i) (p j) + lenP (p k) (p l) < lenP (p i) (p k) + lenP (p j) (p l) ∧
    lenP (p i) (p l) + lenP (p j) (p k) < lenP (p i) (p k) + lenP (p j) (p l) :=
  strictConvexQuad (p i) (p j) (p k) (p l)
    (hp.2 i j k (Or.inl ⟨hij,hjk⟩)) (hp.2 i j l (Or.inl ⟨hij,hjk.trans hkl⟩))
    (hp.2 i k l (Or.inl ⟨hij.trans hjk,hkl⟩)) (hp.2 j k l (Or.inl ⟨hjk,hkl⟩))

theorem witnessSortedImpossible (p : Fin 10 → P) (hp : cyclicConvex p)
    (j k a b : Fin 10) (hjk : j < k) (hab : a < b)
    (haj : a≠j) (hak : a≠k) (hbj : b≠j) (hbk : b≠k)
    (side : (j < a ∧ a < k) ↔ (j < b ∧ b < k))
    (wa : lenP (p a) (p j)=lenP (p a) (p k))
    (wb : lenP (p b) (p j)=lenP (p b) (p k)) : False := by
  by_cases ha : j < a ∧ a < k
  · have hb := side.mp ha
    have hh := (quadOrderCyclic p hp j a b k ha.1 hab hb.2).1
    rw [lenPSymm (p j) (p a),lenPSymm (p j) (p b),wa,wb] at hh
    linarith only [hh]
  · have hb : ¬ (j < b ∧ b < k) := fun h => ha (side.mpr h)
    have oa : a < j ∨ k < a := by grind
    have ob : b < j ∨ k < b := by grind
    rcases oa with oa | oa
    · rcases ob with ob | ob
      · have hh := (quadOrderCyclic p hp a b j k hab ob hjk).2
        rw [wa,wb] at hh
        linarith only [hh]
      · have hh := (quadOrderCyclic p hp a j k b oa hjk ob).1
        rw [lenPSymm (p k) (p b),lenPSymm (p j) (p b),wa,wb] at hh
        linarith only [hh]
    · have hh := (quadOrderCyclic p hp j k a b hjk oa hab).2
      rw [lenPSymm (p j) (p b),lenPSymm (p k) (p a),lenPSymm (p j) (p a),lenPSymm (p k) (p b),
        wa,wb] at hh
      linarith only [hh]

theorem oneWitnessCyclic (p : Fin 10 → P) (hp : cyclicConvex p)
    (j k a b : Fin 10) (hjk : j < k)
    (haj : a≠j) (hak : a≠k) (hbj : b≠j) (hbk : b≠k) (hab : a≠b)
    (side : (j < a ∧ a < k) ↔ (j < b ∧ b < k)) :
    ¬(lenP (p a) (p j)=lenP (p a) (p k) ∧
       lenP (p b) (p j)=lenP (p b) (p k)) := by
  rintro ⟨wa,wb⟩
  rcases lt_or_gt_of_ne hab with ha | hb
  · exact witnessSortedImpossible p hp j k a b hjk ha haj hak hbj hbk side wa wb
  · exact witnessSortedImpossible p hp j k b a hjk hb hbj hbk haj hak side.symm wb wa

#print axioms oneWitnessCyclic
#print axioms strictConvexQuad
#print axioms quadOrderCyclic
end OSP.Decagon
