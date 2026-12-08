import PachGeneric
import PachGrid
import PachPins

open Set Finset Function
namespace OSP.Pach
noncomputable section

def ClosedBox (Y : Fin 3→Finset Plane) (p : Plane) : Prop :=
  ∀ a∈Y 0, ∀ b∈Y 1, ∀ c∈Y 2, ClosedPin p a b c

def StrictBox (Y : Fin 3→Finset Plane) (p : Plane) : Prop :=
  ∀ a∈Y 0, ∀ b∈Y 1, ∀ c∈Y 2, StrictPin p a b c

def DisjointColors (Y : Fin 3→Finset Plane) : Prop :=
  ∀ i j, i≠j → Disjoint (Y i) (Y j)

def CircleColors (Y : Fin 3→Finset Plane) : Prop :=
  ∀ i x, x∈Y i → unitSite x

def StrictArcPrinciple : Prop :=
  ∀ (Y : Fin 3→Finset Plane) (p : Plane), (∀ i,Y i |>.Nonempty) →
    DisjointColors Y → CircleColors Y → StrictBox Y p →
    ∃ i, ShortArc (Y i : Set Plane)

theorem different_colors_ne {Y : Fin 3→Finset Plane} (h : DisjointColors Y)
    {i j : Fin 3} (hij : i≠j) {a b : Plane} (ha : a∈Y i) (hb : b∈Y j) : a≠b :=
  fun he => Finset.disjoint_left.mp (h i j hij) ha (he ▸ hb)

theorem unit_box_small {Y : Fin 3→Finset Plane} {p : Plane}
    (hU : CircleColors Y) (hD : DisjointColors Y) (hp : unitSite p) (hC : ClosedBox Y p) :
    ∃ i, (Y i).card≤1 := by
  classical
  by_cases he : ∃ i, Y i=∅
  · obtain ⟨i,hi⟩ := he
    exact ⟨i,by simp [hi]⟩
  · push_neg at he
    obtain ⟨a,ha⟩ := he 0
    obtain ⟨b,hb⟩ := he 1
    obtain ⟨c,hc⟩ := he 2
    have hvertex (x : Plane) (hx : x∈Y 0) (y : Plane) (hy : y∈Y 1) (z : Plane) (hz : z∈Y 2) : p=x ∨ p=y ∨ p=z :=
      unit_pin_vertex (hU 0 x ‹_›) (hU 1 y ‹_›) (hU 2 z ‹_›) hp
        (different_colors_ne hD (by decide : (0:Fin 3)≠1) ‹_› ‹_›)
        (different_colors_ne hD (by decide : (0:Fin 3)≠2) ‹_› ‹_›)
        (different_colors_ne hD (by decide : (1:Fin 3)≠2) ‹_› ‹_›) (hC x ‹_› y ‹_› z ‹_›)
    rcases hvertex a ha b hb c hc with pa|pb|pc
    · refine ⟨0,(Finset.card_le_card (show Y 0 ⊆ {p} from ?_)).trans (by simp)⟩
      intro x hx
      have hab := different_colors_ne hD (by decide : (0:Fin 3)≠1) ha hb
      have hac := different_colors_ne hD (by decide : (0:Fin 3)≠2) ha hc
      exact Finset.mem_singleton.mpr ((hvertex x hx b hb c hc).resolve_right (by rw [pa]; tauto)).symm
    · refine ⟨1,(Finset.card_le_card (show Y 1 ⊆ {p} from ?_)).trans (by simp)⟩
      intro x hx
      have hab := different_colors_ne hD (by decide : (0:Fin 3)≠1) ha hb
      have hbc := different_colors_ne hD (by decide : (1:Fin 3)≠2) hb hc
      have hp' := (hvertex a ha x hx c hc).resolve_left (by rw [pb]; exact hab.symm)
      exact Finset.mem_singleton.mpr (hp'.resolve_right (by rw [pb]; exact hbc)).symm
    · refine ⟨2,(Finset.card_le_card (show Y 2 ⊆ {p} from ?_)).trans (by simp)⟩
      intro x hx
      have hac := different_colors_ne hD (by decide : (0:Fin 3)≠2) ha hc
      have hbc := different_colors_ne hD (by decide : (1:Fin 3)≠2) hb hc
      have hp' := (hvertex a ha b hb x hx).resolve_left (by rw [pc]; exact hac.symm)
      exact Finset.mem_singleton.mpr (hp'.resolve_left (by rw [pc]; exact hbc.symm)).symm

theorem delete_passing_chords {S : Finset Plane} (hG : Generic S)
    {Y : Fin 3→Finset Plane} (hY : ∀ i, Y i⊆S) (hD : DisjointColors Y)
    {p : Plane} (hp : ¬unitSite p) (hC : ClosedBox Y p) :
    ∃ D : Finset Plane, D.card≤2 ∧ StrictBox (fun i => Y i \ D) p := by
  classical
  let L := Passing S p
  have hE (E : ↥L) : ∃ z : Plane, z∈E.val := by
    obtain ⟨a,b,ha,hb,hn,hEq,hl⟩ := passing_iff.mp E.property
    exact ⟨a,by rw [hEq]; simp⟩
  choose rem hrem using hE
  let D := L.attach.image rem
  have hsize : D.card≤2 := card_image_le.trans (by rw [card_attach]; exact hG p hp)
  have eliminates (a b : Plane) (ha : a∈S) (hb : b∈S) (hab : a≠b) (hl : chordLine a b p)
      (haD : a∉D) (hbD : b∉D) : False := by
    let E : ↥L := ⟨{a,b},passing_iff.mpr ⟨a,b,ha,hb,hab,rfl,hl⟩⟩
    have hm : rem E ∈ D := mem_image_of_mem _ (mem_attach _ _)
    have he := hrem E
    change rem E ∈ ({a,b}:Finset Plane) at he
    rcases (show rem E=a ∨ rem E=b by simpa using he) with h|h
    · exact haD (h ▸ hm)
    · exact hbD (h ▸ hm)
  refine ⟨D,hsize,?_⟩
  intro a ha b hb c hc
  have haY := (mem_sdiff.mp ha).1
  have hbY := (mem_sdiff.mp hb).1
  have hcY := (mem_sdiff.mp hc).1
  by_contra hn
  rcases closed_nonstrict_chord (hC a haY b hbY c hcY) hn with h|h|h
  · exact eliminates a b (hY 0 haY) (hY 1 hbY)
      (different_colors_ne hD (by decide : (0:Fin 3)≠1) haY hbY) h
      (mem_sdiff.mp ha).2 (mem_sdiff.mp hb).2
  · exact eliminates a c (hY 0 haY) (hY 2 hcY)
      (different_colors_ne hD (by decide : (0:Fin 3)≠2) haY hcY) h
      (mem_sdiff.mp ha).2 (mem_sdiff.mp hc).2
  · exact eliminates b c (hY 1 hbY) (hY 2 hcY)
      (different_colors_ne hD (by decide : (1:Fin 3)≠2) hbY hcY) h
      (mem_sdiff.mp hb).2 (mem_sdiff.mp hc).2

theorem circle_grid_arc_bound {n : ℕ} (hn : 0<n) (θ : Fin n→ℝ)
    (hθ : ∀ i, |θ i - (2*Real.pi)*i.val/n| < 1/(n:ℝ))
    {Y : Finset Plane} (hY : Y ⊆ univ.image (fun i => circlePoint (θ i)))
    (hShort : ShortArc (Y : Set Plane)) : (Y.card:ℝ) ≤ (n:ℝ)/6+2 := by
  classical
  let I := univ.filter (fun i => circlePoint (θ i)∈Y)
  have heq : I.image (fun i => circlePoint (θ i)) = Y := by
    ext y
    constructor
    · rintro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp (hY h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have hle : (Y.card:ℝ)≤I.card := by
    rw [← heq]
    exact_mod_cast (card_image_le (s:=I) (f:=fun i => circlePoint (θ i)))
  obtain ⟨a,ha⟩ := hShort
  apply hle.trans
  apply controlled_grid_count hn (show 2<2*Real.pi by linarith [Real.pi_gt_three]) θ hθ (a:=a)
  intro i hi
  have hY' : circlePoint (θ i)∈(Y : Set Plane) := (mem_filter.mp hi).2
  obtain ⟨u,hu,he⟩ := ha hY'
  obtain ⟨k,hk⟩ := circlePoint_eq_mod he
  refine ⟨k,?_ ,?_⟩
  · linarith [hu.1]
  · linarith [hu.2]

theorem planar_circle_finite (strict : StrictArcPrinciple) (n : ℕ) :
    ∃ X : Fin 3→Finset Plane, (∀ i,(X i).card=n) ∧ DisjointColors X ∧ CircleColors X ∧
      ∀ (Y : Fin 3→Finset Plane) (p : Plane), (∀ i,Y i⊆X i) → ClosedBox Y p →
        ∃ i, (Y i).card ≤ (n:ℝ)/6+4 := by
  classical
  by_cases hz : n=0
  · subst n
    exact ⟨fun _ => ∅,by simp,by simp [DisjointColors],by simp [CircleColors],
      fun Y p hY hp => ⟨0,by simp [Finset.subset_empty.mp (hY 0)]⟩⟩
  have hn : 0<n := Nat.pos_of_ne_zero hz
  let target : Fin 3×Fin n→ℝ := fun q => (2*Real.pi)*q.2.val/n
  have hrn : (0:ℝ)<n := by exact_mod_cast hn
  have hrn' : (1:ℝ)≤n := by exact_mod_cast hn
  obtain ⟨θ,hθ,hInj,hG⟩ := controlled_generic_points target (1/(n:ℝ)) (by positivity)
    ((div_le_iff₀ hrn).mpr (by simpa using hrn'))
  let S : Finset Plane := Finset.univ.image (fun q => circlePoint (θ q))
  let X : Fin 3→Finset Plane := fun i => univ.image (fun j => circlePoint (θ (i,j)))
  have hX (i : Fin 3) : X i ⊆ S := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_univ (i,j))
  have hXc (i : Fin 3) : (X i).card=n := by
    have hi : Injective (fun j : Fin n => circlePoint (θ (i,j))) :=
      fun _ _ he => congrArg Prod.snd (hInj he)
    simp [X,Finset.card_image_of_injective _ hi]
  have hDX : DisjointColors X := by
    intro i j hin
    apply Finset.disjoint_left.mpr
    intro x hi hj
    obtain ⟨s,_,h1⟩ := mem_image.mp hi
    obtain ⟨t,_,h2⟩ := mem_image.mp hj
    exact hin (congrArg Prod.fst (hInj (h1.trans h2.symm)))
  have hUX : CircleColors X := by
    intro i x hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact circlePoint_unit _
  refine ⟨X,hXc,hDX,hUX,?_⟩
  intro Y p hY hC
  have hUY : CircleColors Y := fun i x hx => hUX i x (hY i hx)
  have hDY : DisjointColors Y := fun i j h => (hDX i j h).mono (hY i) (hY j)
  by_cases hp : unitSite p
  · obtain ⟨i,hi⟩ := unit_box_small hUY hDY hp hC
    refine ⟨i,?_⟩
    have hh : ((Y i).card:ℝ)≤1 := by exact_mod_cast hi
    linarith [hrn.le]
  obtain ⟨D,hD,hStrict⟩ := delete_passing_chords hG (fun i => (hY i).trans (hX i)) hDY hp hC
  let Z : Fin 3→Finset Plane := fun i => Y i \ D
  have hLoss (i : Fin 3) : (Y i).card ≤ (Z i).card + D.card :=
    (Finset.card_le_card (show Y i⊆Z i∪D by intro x hx; by_cases he:x∈D <;> simp [Z,hx,he])).trans (Finset.card_union_le _ _)
  by_cases hZ : ∀ i, (Z i).Nonempty
  · obtain ⟨i,hi⟩ := strict Z p hZ
      (fun i j h => (hDY i j h).mono sdiff_subset sdiff_subset)
      (fun i x hx => hUY i x (Finset.mem_sdiff.mp hx).1) hStrict
    have hArc := circle_grid_arc_bound hn (fun j => θ (i,j)) (fun j => hθ (i,j))
      ((sdiff_subset : Z i⊆Y i).trans (hY i)) hi
    have hh : (D.card:ℝ)≤2 := by exact_mod_cast hD
    have hl : ((Y i).card:ℝ) ≤ (Z i).card+D.card := by exact_mod_cast hLoss i
    exact ⟨i,by linarith⟩
  · push_neg at hZ
    obtain ⟨i,hi⟩ := hZ
    have hz : Z i=∅ := hi
    have hh : (D.card:ℝ)≤2 := by exact_mod_cast hD
    have hl : ((Y i).card:ℝ) ≤ (Z i).card+D.card := by exact_mod_cast hLoss i
    rw [hz,Finset.card_empty,Nat.cast_zero,zero_add] at hl
    exact ⟨i,by linarith [hrn.le]⟩

#print axioms planar_circle_finite
end
end OSP.Pach
