import Green25Level
import Green25NearTail

namespace OSP.Green25

def lowDist (H : ℕ) (a : Fin (H*2)) : ℕ :=
  if (a:ℕ) < H then H-1-(a:ℕ) else (a:ℕ)-H

theorem lowDist_formula (H : ℕ) (a : Fin (H*2)) :
    |((a:ℕ):ℝ)-H+1/2| = (lowDist H a : ℝ) + 1/2 := by
  by_cases h : (a:ℕ) < H
  · have h' : (a:ℕ) ≤ H-1 := by omega
    have hc : ((a:ℕ):ℝ)+1 ≤ H := by exact_mod_cast Nat.succ_le_of_lt h
    rw [lowDist, if_pos h, Nat.cast_sub h', Nat.cast_sub (by omega : 1≤H)]
    simp only [Nat.cast_one]
    rw [abs_of_nonpos (by linarith)]
    ring
  · have h' : H ≤ (a:ℕ) := Nat.le_of_not_gt h
    have hc : (H:ℝ) ≤ ((a:ℕ):ℝ) := by exact_mod_cast h'
    rw [lowDist, if_neg h, Nat.cast_sub h', abs_of_nonneg (by linarith)]

theorem low_near_card (H : ℕ) (hH : 0 < H) (δ : ℝ) (hδ : 0 ≤ δ) :
    ((Finset.univ.filter (fun a : Fin (H*2) => |((a:ℕ):ℝ)-H+1/2| / (2*(H:ℝ)) < δ)).card : ℝ) ≤
      4*δ*(H*2 : ℕ) := by
  classical
  let T := Finset.univ.filter (fun a : Fin (H*2) => |((a:ℕ):ℝ)-H+1/2| / (2*(H:ℝ)) < δ)
  let L := ⌊δ*(2*(H:ℝ))+1/2⌋₊
  let f (a : Fin (H*2)) := (decide ((a:ℕ)<H),lowDist H a)
  have hh : (0:ℝ)<2*(H:ℝ) := by positivity
  by_cases hn : T.Nonempty
  · obtain ⟨a,ha⟩ := hn
    have ha' := (div_lt_iff₀ hh).mp (Finset.mem_filter.mp ha).2
    rw [lowDist_formula] at ha'
    have hδH : (1:ℝ)/2 ≤ δ*(2*(H:ℝ)) := by
      have hc : 0≤(lowDist H a:ℝ) := by positivity
      linarith only [ha',hc]
    have hf : Set.MapsTo f (T : Set (Fin (H*2)))
        ((Finset.univ : Finset Bool) ×ˢ Finset.range L : Finset (Bool × ℕ)) := by
      intro w hw
      have h := (div_lt_iff₀ hh).mp (Finset.mem_filter.mp hw).2
      rw [lowDist_formula] at h
      have hc : ((lowDist H w+1 : ℕ) : ℝ) ≤ δ*(2*(H:ℝ))+1/2 := by push_cast; linarith
      have hs : lowDist H w+1 ≤ L := Nat.le_floor hc
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr hs⟩
    have hi : (T : Set (Fin (H*2))).InjOn f := by
      intro x hx y hy h
      have hside : decide ((x:ℕ)<H) = decide ((y:ℕ)<H) := congrArg Prod.fst h
      have hd : lowDist H x = lowDist H y := congrArg Prod.snd h
      apply Fin.ext
      by_cases hx' : (x:ℕ)<H <;> by_cases hy' : (y:ℕ)<H
      · simp only [lowDist,if_pos hx',if_pos hy'] at hd
        omega
      · simp [hx',hy'] at hside
      · simp [hx',hy'] at hside
      · simp only [lowDist,if_neg hx',if_neg hy'] at hd
        omega
    have hs := Finset.card_le_card_of_injOn f hf hi
    simp only [Finset.card_product,Finset.card_univ,Fintype.card_bool,Finset.card_range] at hs
    have hsr : (T.card : ℝ) ≤ 2*(L:ℝ) := by exact_mod_cast hs
    have hL : (L:ℝ) ≤ δ*(2*(H:ℝ))+1/2 := Nat.floor_le (by positivity)
    push_cast
    change (T.card : ℝ) ≤ _
    linarith only [hsr,hL,hδH]
  · have hh' : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    change (T.card : ℝ) ≤ _
    rw [hh',Finset.card_empty,Nat.cast_zero]
    positivity

#print axioms low_near_card

noncomputable def nearLevel (m k : ℕ) (δ : ℝ) : Finset (Fin (2^m)) :=
  Finset.univ.filter fun a => |normalizedRemainder (a : ℕ) k| < δ

theorem nearLevel_card (m k : ℕ) (hk : k+1 ≤ m) (δ : ℝ) (hδ : 0 ≤ δ) :
    ((nearLevel m k δ).card : ℝ) ≤ ((2:ℕ)^m : ℝ)*(4*δ) := by
  classical
  let H : ℕ := 2^k
  let L : ℕ := 2^(m-(k+1))
  let T : Finset (Fin (H*2)) :=
    Finset.univ.filter fun a => |((a:ℕ):ℝ)-H+1/2| / (2*(H:ℝ)) < δ
  let e := levelSplit m k hk
  have hmem (p : Fin L × Fin (H*2)) :
      e p ∈ nearLevel m k δ ↔ p.2 ∈ T := by
    have h := fullCentered_levelSplit m k hk p
    unfold fullCentered lowCentered at h
    simp only [nearLevel,T,Finset.mem_filter,Finset.mem_univ,true_and]
    change |normalizedRemainder (e p : ℕ) k| < δ ↔
      |((p.2:ℕ):ℝ)-H+1/2| / (2*(H:ℝ)) < δ
    constructor <;> intro h' <;> linarith only [h,h']
  have he : nearLevel m k δ = ((Finset.univ : Finset (Fin L)) ×ˢ T).image e := by
    ext a
    have hx : e (e.symm a) = a := e.apply_symm_apply _
    constructor
    · intro h
      have ht : (e.symm a).2 ∈ T := (hmem _).mp (by simpa only [hx] using h)
      exact Finset.mem_image.mpr ⟨e.symm a,Finset.mem_product.mpr ⟨Finset.mem_univ _,ht⟩,hx⟩
    · rintro h
      obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp h
      exact (hmem _).mpr (Finset.mem_product.mp hp).2
  rw [he,Finset.card_image_of_injective _ e.injective,Finset.card_product,Finset.card_univ,Fintype.card_fin]
  push_cast
  have hT : (T.card:ℝ) ≤ 4*δ*(H*2 : ℕ) := low_near_card H (Nat.two_pow_pos k) δ hδ
  have hfact : (2:ℕ)^m = L*(H*2) := (levelFactor m k hk).symm
  have hfact' : (2:ℝ)^m = (L:ℝ)*((H:ℝ)*2) := by exact_mod_cast hfact
  rw [hfact']
  push_cast
  push_cast at hT
  calc
    _ ≤ (L:ℝ)*(4*δ*((H:ℝ)*2)) := mul_le_mul_of_nonneg_left hT (by positivity)
    _ = _ := by ring

#print axioms nearLevel_card
end OSP.Green25
