import H52

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

variable (W U : S.Walls z)

theorem apart (h : W.pair U) (i : I) (hi : i=W.a ∨ i=W.b) : i ≠ U.a ∧ i ≠ U.b := by
  obtain ⟨d,hw,hu⟩ := h 0 1
  have hz : S.normal i d = 0 := by
    rcases hi with rfl|rfl
    · exact hw
    exact (W.swap_f d).trans (by rw [hw,neg_zero])
  constructor
  · intro e;rw [e] at hz;exact zero_ne_one ((show U.f d = 0 from hz).symm.trans hu)
  intro e;rw [e] at hz
  have h₀ : U.swap.f d = 0 := hz
  rw [swap_f,hu] at h₀;norm_num at h₀

variable [Fintype I]
theorem ThinBand.misses {g : I} (hs : W.ThinBand U g)
    (hsep : W.pair U) (hg : g ≠ W.a) (hg' : g ≠ U.a)
    (ht : ∃ d, W.f d = 0 ∧ U.f d = 1 ∧ S.normal g d = 0) : ¬ W.touches g := by
  rintro ⟨v,hv,ha|ha⟩
  · obtain ⟨w,hw,hw',hd⟩ := W.distract U g v ((S.level_zero _ _).mp ha) hv ht
    have h₀ := (S.level_zero _ _).mpr hw
    have h₁ := hs v hv;have h₂ := hs w hw'
    have hne := Ne.symm (W.apart U hsep W.a (.inl rfl)).2
    rcases (show S.level U.a v = 3 ∨ S.level U.a w = 3 by omega) with h|h
    · exact W.no_corner U hs hg hne v hv ha h
    exact W.no_corner U hs hg hne w hw' h₀ h
  have h₁ := hs v hv;have h₂ := W.depth v;have h₃ := U.box v
  exact U.no_corner W (ThinBand.swap W U hs) hg' (W.apart U hsep W.b (.inr rfl)).1
    v hv (by omega) (by omega)

theorem no_thin {i g : I} (hf : W.slot U i g) (hs : W.ThinBand U g) : False := by
  have hsep : W.pair U := by
    intro a b;obtain ⟨d,hw,hu,_⟩ := hf a b 0 0;exact ⟨d,hw,hu⟩
  have hsep' : U.pair W := by
    intro b a;obtain ⟨d,hw,hu⟩ := hsep a b;exact ⟨d,hu,hw⟩
  obtain ⟨q,hq,hq',_,hg⟩ := hf 0 0 0 1
  have hn (l : I) (hl : S.normal l q = 0) : g ≠ l := by
    intro e;rw [e,hl] at hg;exact zero_ne_one hg
  obtain ⟨p,hp,hp',_,hp''⟩ := hf 0 1 0 0
  obtain ⟨r,hr,hr',_,hr''⟩ := hf 1 0 0 0
  rcases W.meet U (W.apart U hsep) g with h|h
  · exact ThinBand.misses W U hs hsep (hn _ hq) (hn _ hq') ⟨p,hp,hp',hp''⟩ h
  exact ThinBand.misses U W (ThinBand.swap W U hs) hsep' (hn _ hq') (hn _ hq) ⟨r,hr',hr,hr''⟩ h

end Oda.Concrete.Smooth.Walls

