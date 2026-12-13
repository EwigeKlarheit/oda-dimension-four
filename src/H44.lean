import H43

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth.Walls
open OdaXII Oda.Assembly Oda.Concrete.Planar
variable {I : Type*} {V : Finset L4} {z : L4} {S : Smooth V I}
variable {W U : S.Walls z} {m : ℤ} {A : W.Over U m} {h : W.pair U}

namespace Over
variable [Fintype I] (A : W.Over U 2) (B : W.Over U 1) (h : W.pair U)

theorem roll (hd : ∀ i, 3 ≤ S.D z i) {T : Finset I} (G : B.Cut h T) :
    ∃ x, (B.pad h).holds (bank S) x ∧ A.Safe h T (z-x) := by
  letI : Nonempty T := G.inhabited
  obtain ⟨p,hp,hp'⟩ := bridge h A B hd
  have hp₀ : (B.pad h).body (bank S) p := (B.body h).mpr (by simpa using hp)
  have hp₁ : (B.pad h).body (fun i : T => bank S i) p := ⟨hp₀.1,fun i => hp₀.2 i⟩
  have hm (i : T) : ∃ y, (B.pad h).holds (fun i : T => A.cutrow h i) y ∧
      ((A.cutrow h i).s y:ℝ) ≤ (A.cutrow h i).r p := by
    have hex : ∃ y ∈ A.crew h, S.normal i (embed z-p) ≤ S.normal i (embed y) := by
      by_contra! hn
      have hh : convexHull ℝ (embed '' A.crew h) ⊆ {q | S.normal i q < S.normal i (embed z-p)} := by
        refine convexHull_min ?_ (convex_halfSpace_lt (S.normal i).isLinear _)
        rintro _ ⟨y,hy,rfl⟩;exact hn _ hy
      exact lt_irrefl (S.normal i (embed z-p)) (hh hp')
    obtain ⟨y,hy,hy'⟩ := hex
    refine ⟨z-y,(safe_iff A B h _).mp (by rw [sub_sub_cancel];exact safe_of A B h G hy),?_⟩
    rw [← Row.at_int,Row.r,Row.r,map_sub,map_sub]
    rw [map_sub] at hy'
    exact add_le_add_right (show S.normal i (embed z) - S.normal i (embed y) ≤ S.normal i p by
      linarith) _
  obtain ⟨x,hx,hx'⟩ := (B.pad h).cage _ _ G.bounded G.wheel
    (fun i => show S.row (i : I) = - -(S.row i) by rw [neg_neg]) hp₁ hm
  exact ⟨x,Cut.holds B h G hx,(safe_iff A B h _).mpr hx'⟩

theorem lift_if (hd : ∀ i, 3 ≤ S.D z i) {T : Finset I} (G : B.Cut h T)
    (hn : ∀ y, A.Safe h T y → (A.pad h).holds (bank S) y) :
    ∃ x, Site V 1 x ∧ Site V 1 (z-x) ∧ W.p x = S.height W.a - 1 ∧ U.p x = S.height U.a - 1 := by
  obtain ⟨x,hx,hx'⟩ := roll A B h hd G
  have ha := ((A.body h).mp ((A.pad h).real_of_int _ (hn _ hx'))).1
  have hb := ((B.body h).mp ((B.pad h).real_of_int _ hx)).1
  obtain ⟨hw,hu⟩ := (W.deck_site U h B.x x).mp hx.1
  exact ⟨x,one_site.mpr hb,one_site.mpr ha,hw.trans B.first,hu.trans B.second⟩

end Over

end Oda.Concrete.Smooth.Walls

