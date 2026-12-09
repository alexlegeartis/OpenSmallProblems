import BorsukSevenThickTableReal
namespace OSP.Borsuk.ThickCertificate

/-- A checked contiguous list of closed rational intervals covers the full
real interval from its input start to its returned endpoint. -/
def intervalChain (start : Rat) : List (Rat×Rat) → Option Rat
  | [] => some start
  | (a,b)::rest => if start=a ∧ a≤b then intervalChain b rest else none

theorem select_interval {xs : List (Rat×Rat)} {a b : Rat} {r : ℝ}
    (h : intervalChain a xs=some b) (ha : (a:ℝ)≤r) (hb : r≤b) :
    r=(b:ℝ) ∨ ∃ q∈xs, (q.1:ℝ)≤r ∧ r≤q.2 := by
  induction xs generalizing a with
  | nil =>
    simp only [intervalChain,Option.some.injEq] at h
    subst b
    exact Or.inl (le_antisymm hb ha)
  | cons q t ih =>
    rw [intervalChain] at h
    split at h
    next hq =>
      obtain ⟨hqa,hqb⟩ := hq
      have hx : (q.1:ℝ)≤r := by simpa [hqa] using ha
      by_cases hr : r≤(q.2:ℝ)
      · exact Or.inr ⟨q,.head _,hx,hr⟩
      · rcases ih h ((lt_of_not_ge hr).le) with ht|⟨u,hu,ha',hb'⟩
        · exact Or.inl ht
        · exact Or.inr ⟨u,.tail _ hu,ha',hb'⟩
    next => contradiction

theorem select_interval_inclusive {xs : List (Rat×Rat)} {a b : Rat} {r : ℝ}
    (h : intervalChain a xs=some b) (hn : xs≠[])
    (ha : (a:ℝ)≤r) (hb : r≤b) :
    ∃ q∈xs, (q.1:ℝ)≤r ∧ r≤q.2 := by
  induction xs generalizing a with
  | nil => exact (hn rfl).elim
  | cons q t ih =>
    rw [intervalChain] at h
    split at h
    next hq =>
      obtain ⟨hqa,_⟩ := hq
      have hx : (q.1:ℝ)≤r := by simpa [hqa] using ha
      by_cases hr : r≤(q.2:ℝ)
      · exact ⟨q,.head _,hx,hr⟩
      · have ht : t≠[] := by
          intro hh
          subst t
          simp only [intervalChain,Option.some.injEq] at h
          subst b
          exact hr hb
        obtain ⟨u,hu,hu₁,hu₂⟩ := ih h ht (lt_of_not_ge hr).le
        exact ⟨u,.tail _ hu,hu₁,hu₂⟩
    next => contradiction

def rowRLo : Fin 14 → Rat := ![65128/100000,6514/10000,6515/10000,65165/100000,
  6518/10000,652/1000,65225/100000,6525/10000,653/1000,6535/10000,
  654/1000,655/1000,656/1000,657/1000]

def rowRHi : Fin 14 → Rat := ![6514/10000,6515/10000,65165/100000,6518/10000,
  652/1000,65225/100000,6525/10000,653/1000,6535/10000,654/1000,
  655/1000,656/1000,657/1000,6576/10000]

def rowIntervals : List (Rat×Rat) :=
  (List.finRange 14).map fun i=>(rowRLo i,rowRHi i)

theorem radius_chain : intervalChain (65128/100000) rowIntervals=some (6576/10000) := by decide +kernel

theorem select_radius_band {r : ℝ} (ha : 65128/100000≤r) (hb : r≤6576/10000) :
    ∃ i : Fin 14, (rowRLo i:ℝ)≤r ∧ r≤rowRHi i := by
  have ha' : ((65128/100000:Rat):ℝ)≤r := by norm_num at ha ⊢; exact ha
  have hb' : r≤((6576/10000:Rat):ℝ) := by norm_num at hb ⊢; exact hb
  obtain ⟨q,hq,hl,hu⟩ := select_interval_inclusive radius_chain (by decide +kernel) ha' hb'
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
  exact ⟨i,hl,hu⟩

#print axioms select_radius_band
def rowH : Fin 14 → Rat := ![61000000/1000000000, 61500000/1000000000, 61500000/1000000000, 61500000/1000000000, 61500000/1000000000, 62000000/1000000000, 62500000/1000000000, 62500000/1000000000, 63000000/1000000000, 64000000/1000000000, 67000000/1000000000, 71000000/1000000000, 74000000/1000000000, 78000000/1000000000]
def rowT : Fin 14 → Rat := ![416450000/1000000000, 415710000/1000000000, 414590000/1000000000, 413450000/1000000000, 411930000/1000000000, 410010000/1000000000, 408070000/1000000000, 404110000/1000000000, 400050000/1000000000, 395890000/1000000000, 387270000/1000000000, 378210000/1000000000, 368730000/1000000000, 362810000/1000000000]
def rowU : Fin 14 → Rat := ![418610000/1000000000, 419650000/1000000000, 421230000/1000000000, 422830000/1000000000, 424930000/1000000000, 427570000/1000000000, 430210000/1000000000, 435510000/1000000000, 440850000/1000000000, 446190000/1000000000, 456930000/1000000000, 467730000/1000000000, 478550000/1000000000, 485070000/1000000000]
def rowEll : Fin 14 → Rat := ![151668724/1000000000, 151356080/1000000000, 151095500/1000000000, 150704556/1000000000, 150313520/1000000000, 149792000/1000000000, 149139876/1000000000, 148487500/1000000000, 147182000/1000000000, 145875500/1000000000, 144568000/1000000000, 141950000/1000000000, 139328000/1000000000, 136702000/1000000000]

def forBand (i : Fin 14) : List ThickBox := boxes.filter (fun x=>x.band==i.val)

def bandOK (i : Fin 14) : Bool :=
    !(forBand i).isEmpty &&
    decide (intervalChain (p0 i) ((forBand i).map (fun x=>(x.pLo,x.pHi)))=some (rowEll i)) &&
    (forBand i).all (fun x=>decide
      (x.r=rowRLo i ∧ x.R=rowRHi i ∧ x.H=rowH i ∧ x.T=rowT i ∧ x.U=rowU i ∧ x.ell=rowEll i))

theorem verified_bands : (List.finRange 14).all bandOK = true := by decide +kernel

theorem select_weight_box (i : Fin 14) {p : ℝ} (hp : (p0 i:ℝ)≤p) (hP : p≤rowEll i) :
    ∃ x∈boxes, (x.pLo:ℝ)≤p ∧ p≤x.pHi ∧ x.r=rowRLo i ∧ x.R=rowRHi i ∧
      x.H=rowH i ∧ x.T=rowT i ∧ x.U=rowU i ∧ x.ell=rowEll i := by
  have h := List.all_eq_true.mp verified_bands i (List.mem_finRange i)
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true] at h
  obtain ⟨⟨hn,hi⟩,hc⟩ := h
  have hn' : ((forBand i).map (fun x=>(x.pLo,x.pHi)))≠[] := by
    intro hnil
    have h' := List.map_eq_nil_iff.mp hnil
    simp [h'] at hn
  obtain ⟨x,hx,hl,hu⟩ := select_interval_inclusive hi hn' hp hP
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hx
  have hb' := List.mem_filter.mp hb
  have hbr := of_decide_eq_true (List.all_eq_true.mp hc b hb)
  exact ⟨b,hb'.1,hl,hu,hbr⟩

#print axioms select_weight_box
end OSP.Borsuk.ThickCertificate
