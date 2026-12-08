import StarBESHypergraph
import StarBESCut
namespace OSP.StarBES
noncomputable section
open Finset
open scoped Classical

def incident {V : Type} (e f : V×V) : Prop :=
  e.1=f.1 ∨ e.1=f.2 ∨ e.2=f.1 ∨ e.2=f.2

def supports {V : Type} (e : V×V) (v w : V) : Prop := e=(v,w) ∨ e=(w,v)

def FourTrail {V : Type} (a b c d : V×V) : Prop :=
  a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d ∧
  ∃ v₀ v₁ v₂ v₃ v₄ : V, supports a v₀ v₁ ∧ supports b v₁ v₂ ∧ supports c v₂ v₃ ∧ supports d v₃ v₄

structure GraphStar {V Z : Type} (E : Finset (V×V)) (χ : V×V→Z) : Prop where
  loopless : ∀ e∈E, e.1≠e.2
  simple : ∀ e∈E, (e.2,e.1) ∉ E
  proper : ∀ e∈E, ∀ f∈E, e≠f → incident e f → χ e≠χ f
  noAlternating : ∀ a∈E, ∀ b∈E, ∀ c∈E, ∀ d∈E,
    FourTrail a b c d → χ a=χ c → χ b=χ d → χ a≠χ b → False

/-- In a proper coloring, a two-colored four-edge trail is a four-edge path or a four-cycle. -/
theorem trail_vertices {V Z : Type} {E : Finset (V×V)} {χ : V×V→Z}
    (hp : ∀ e∈E, ∀ f∈E, e≠f → incident e f → χ e≠χ f)
    (hl : ∀ e∈E, e.1≠e.2) (hs : ∀ e∈E,(e.2,e.1)∉E)
    {a b c d : V×V} (ha : a∈E) (hb : b∈E) (hc : c∈E) (hd : d∈E)
    (ht : FourTrail a b c d) (hac : χ a=χ c) (hbd : χ b=χ d) :
    ∃ v₀ v₁ v₂ v₃ v₄ : V,
      supports a v₀ v₁ ∧ supports b v₁ v₂ ∧ supports c v₂ v₃ ∧ supports d v₃ v₄ ∧
      v₀≠v₁ ∧ v₀≠v₂ ∧ v₀≠v₃ ∧ v₁≠v₂ ∧ v₁≠v₃ ∧ v₁≠v₄ ∧
      v₂≠v₃ ∧ v₂≠v₄ ∧ v₃≠v₄ := by
  obtain ⟨hab,hac',had,hbc,hbd',hcd,v₀,v₁,v₂,v₃,v₄,ha',hb',hc',hd'⟩ := ht
  have hl' {e : V×V} (he:e∈E) {x y} (hse : supports e x y) : x≠y := by
    rcases hse with rfl|rfl
    · exact hl _ he
    · exact (hl _ he).symm
  have hshort {e f : V×V} (he:e∈E) (hf:f∈E) (hne:e≠f) {x y z : V}
      (h₁:supports e x y) (h₂:supports f y z) : x≠z := by
    intro h; subst z
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl
    · exact hs _ he hf
    · exact hne rfl
    · exact hne rfl
    · exact hs _ he hf
  have hlong {e f : V×V} (he:e∈E) (hf:f∈E) (hne:e≠f) {x p q y : V}
      (h₁:supports e x p) (h₂:supports f q y) (hcol : χ e=χ f) : x≠y := by
    intro h; subst y
    apply hp _ he _ hf hne _ hcol
    rcases h₁ with rfl|rfl <;> rcases h₂ with rfl|rfl <;> simp [incident]
  exact ⟨v₀,v₁,v₂,v₃,v₄,ha',hb',hc',hd',hl' ha ha',hshort ha hb hab ha' hb',
    hlong ha hc hac' ha' hc' hac,hl' hb hb',hshort hb hc hbc hb' hc',
    hlong hb hd hbd' hb' hd' hbd,hl' hc hc',hshort hc hd hcd hc' hd',hl' hd hd'⟩

section CutEncoding
variable {V Z : Type} (f : V→Bool)

abbrev Left := {v : V // f v = false}
abbrev Right := {v : V // f v = true}

def orientation (x : {e : V×V // f e.1 ≠ f e.2}) : Left f×Right f :=
  if h : f x.val.1 = false then
    (⟨x.val.1,h⟩,⟨x.val.2,by
      have hx := x.property; rw [h] at hx
      cases he : f x.val.2 <;> simp_all⟩)
  else
    (⟨x.val.2,by
      have ha : f x.val.1 = true := by cases he : f x.val.1 <;> simp_all
      have hx := x.property; rw [ha] at hx
      cases he : f x.val.2 <;> simp_all⟩,
      ⟨x.val.1,by cases he : f x.val.1 <;> simp_all⟩)

theorem orientation_supports (u : {e : V×V // f e.1 ≠ f e.2}) :
    supports u.val (orientation f u).1.val (orientation f u).2.val := by
  unfold orientation
  split <;> simp [supports]

theorem orientation_inj (E : Finset (V×V)) (h : ∀ e∈E, (e.2,e.1)∉E) :
    Function.Injective (fun e : cut E f => orientation f ⟨e.val, (mem_filter.mp e.property).2⟩) := by
  intro a b heq
  have ha := orientation_supports f ⟨a.val,(mem_filter.mp a.property).2⟩
  have hb := orientation_supports f ⟨b.val,(mem_filter.mp b.property).2⟩
  change orientation f ⟨a.val,(mem_filter.mp a.property).2⟩ =
    orientation f ⟨b.val,(mem_filter.mp b.property).2⟩ at heq
  rw [heq] at ha
  have hmemA := (mem_filter.mp a.property).1
  have hmemB := (mem_filter.mp b.property).1
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · exact Subtype.ext (ha.trans hb.symm)
  · exfalso
    apply h a.val hmemA
    rwa [ha,← hb]
  · exfalso
    apply h a.val hmemA
    rwa [ha,← hb]
  · exact Subtype.ext (ha.trans hb.symm)

def cutOrient (E : Finset (V×V)) (e : cut E f) : Left f × Right f :=
  orientation f ⟨e.val,(mem_filter.mp e.property).2⟩

theorem cutOrient_support (E : Finset (V×V)) (e : cut E f) :
    supports e.val (cutOrient f E e).1.val (cutOrient f E e).2.val :=
  orientation_supports f ⟨e.val,(mem_filter.mp e.property).2⟩

theorem supports_symm {e : V×V} {v w:V} : supports e v w → supports e w v := Or.symm

theorem supports_incident_left {e g : V×V} {v w z : V}
    (he : supports e v w) (hg : supports g v z) : incident e g := by
  rcases he with rfl|rfl <;> rcases hg with rfl|rfl <;> simp [incident]

def cutTriple (E : Finset (V×V)) (χ : V×V→Z) (e : cut E f) : Trip (Left f) (Right f) Z :=
  ((cutOrient f E e).1,(cutOrient f E e).2,χ e.val)

theorem cutTriple_inj (E : Finset (V×V)) (χ : V×V→Z) (h : GraphStar E χ) :
    Function.Injective (cutTriple f E χ) := by
  intro a b he
  exact orientation_inj f E h.simple (congrArg (fun t => (t.1,t.2.1)) he)

def cutTriples (E : Finset (V×V)) (χ : V×V→Z) (h : GraphStar E χ) :
    Finset (Trip (Left f) (Right f) Z) :=
  (Finset.univ : Finset (cut E f)).map ⟨cutTriple f E χ,cutTriple_inj f E χ h⟩

theorem cutTriples_card (E : Finset (V×V)) (χ : V×V→Z) (h : GraphStar E χ) :
    (cutTriples f E χ h).card=(cut E f).card := by simp [cutTriples]

theorem cut_linear (E : Finset (V×V)) (χ : V×V→Z) (h : GraphStar E χ) :
    LinearIn (cutTriples f E χ h).toList := by
  intro a ha b hb hne
  obtain ⟨v,_,rfl⟩ := mem_map.mp (mem_toList.mp ha)
  obtain ⟨w,_,rfl⟩ := mem_map.mp (mem_toList.mp hb)
  have hv : v.val∈E := (mem_filter.mp v.property).1
  have hw : w.val∈E := (mem_filter.mp w.property).1
  have hne' : v.val≠w.val := fun H => hne (congrArg (cutTriple f E χ) (Subtype.ext H))
  have sv := cutOrient_support f E v
  have sw := cutOrient_support f E w
  refine ⟨?_,?_,?_⟩
  · rintro ⟨e₁,e₂⟩
    exact hne (Prod.ext e₁ (Prod.ext e₂ (by
      have H := orientation_inj f E h.simple (Prod.ext e₁ e₂)
      rw [H])))
  · rintro ⟨e₁,e₂⟩
    have he : (cutOrient f E v).1.val=(cutOrient f E w).1.val := congrArg Subtype.val e₁
    rw [← he] at sw
    exact h.proper _ hv _ hw hne' (supports_incident_left sv sw) e₂
  · rintro ⟨e₁,e₂⟩
    have he : (cutOrient f E v).2.val=(cutOrient f E w).2.val := congrArg Subtype.val e₁
    rw [← he] at sw
    exact h.proper _ hv _ hw hne' (supports_incident_left (supports_symm sv) (supports_symm sw)) e₂

theorem cut_star (E : Finset (V×V)) (χ : V×V→Z) (h : GraphStar E χ) :
    StarOn (cutTriples f E χ h).toList := by
  intro a ha b hb c hc d hd hAlt
  obtain ⟨v,_,rfl⟩ := mem_map.mp (mem_toList.mp ha)
  obtain ⟨w,_,rfl⟩ := mem_map.mp (mem_toList.mp hb)
  obtain ⟨x,_,rfl⟩ := mem_map.mp (mem_toList.mp hc)
  obtain ⟨y,_,rfl⟩ := mem_map.mp (mem_toList.mp hd)
  have mem (e : cut E f) : e.val∈E := (mem_filter.mp e.property).1
  have diff {a b : cut E f} : cutTriple f E χ a ≠ cutTriple f E χ b → a.val ≠ b.val :=
    fun H hh => H (congrArg _ (Subtype.ext hh))
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hs⟩ := hAlt
  apply h.noAlternating _ (mem v) _ (mem w) _ (mem x) _ (mem y) _ h₇ h₈ h₉
  refine ⟨diff h₁,diff h₂,diff h₃,diff h₄,diff h₅,diff h₆,?_⟩
  have sv := cutOrient_support f E v
  have sw := cutOrient_support f E w
  have sx := cutOrient_support f E x
  have sy := cutOrient_support f E y
  rcases hs with ⟨H₁,H₂,H₃⟩|⟨H₁,H₂,H₃⟩
  · have e₁ : (cutOrient f E v).1.val=(cutOrient f E w).1.val := congrArg Subtype.val H₁
    have e₂ : (cutOrient f E w).2.val=(cutOrient f E x).2.val := congrArg Subtype.val H₂
    have e₃ : (cutOrient f E x).1.val=(cutOrient f E y).1.val := congrArg Subtype.val H₃
    exact ⟨_,_,_,_,_,supports_symm sv,by rw [e₁]; exact sw,
      by rw [e₂]; exact supports_symm sx, by rw [e₃]; exact sy⟩
  · have e₁ : (cutOrient f E v).2.val=(cutOrient f E w).2.val := congrArg Subtype.val H₁
    have e₂ : (cutOrient f E w).1.val=(cutOrient f E x).1.val := congrArg Subtype.val H₂
    have e₃ : (cutOrient f E x).2.val=(cutOrient f E y).2.val := congrArg Subtype.val H₃
    exact ⟨_,_,_,_,_,sv,by rw [e₁]; exact supports_symm sw,
      by rw [e₂]; exact sx, by rw [e₃]; exact supports_symm sy⟩

def sideEquiv : Left f ⊕ Right f ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun v := if h : f v=false then Sum.inl ⟨v,h⟩
    else Sum.inr ⟨v,by cases he:f v <;> simp_all⟩
  left_inv v := by
    rcases v with a|b
    · simp [a.property]
    · simp [b.property]
  right_inv v := by dsimp; split <;> rfl

end CutEncoding
end
end OSP.StarBES
