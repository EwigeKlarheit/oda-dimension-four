import J37

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Label
variable {i : I} {b : ℤ} {T : Finset I} (L : S.Label z i b T)
include L

variable {v w : V} {p q : I} (hm : T.card=3) (E : Ends S i T v w p q)
include hm E


theorem width_low (hd : ∀ j, 3 ≤ S.D z j) {x : L4} (hx : S.sl i x = 1 ∨ S.sl i x = 2)
    (hl : ∀ j ∈ T, 1 ≤ S.sl j x) :
    bump S i p (S.sl i x) + bump S i q (S.sl i x) ≤ S.sl p x + S.sl q x := by
  rcases hx with h|h
  · simpa [bump,h] using L.width_one hm E h hl
  rw [h];exact L.width_two hm E hd h hl

theorem lift_point (hd : ∀ j, 3 ≤ S.D z j) {x : L4} (hx : S.sl i x = 1 ∨ S.sl i x = 2)
    (hl : ∀ j ∈ T, 1 ≤ S.sl j x)
    (hp : bump S i p (S.sl i x) ≤ S.sl p x)
    (hq : bump S i q (S.sl i x) ≤ S.sl q x) : Site V 1 x := by
  have he (u : V) (hu : S.level i u = 0) (r) (hr : r ∈ extra S i T u) :
      bump S i r (S.sl i x) ≤ S.sl r x := by
    rcases L.cover_ends hm E hu hr with h|h
    · subst r;exact hp
    subst r;exact hq
  have hg (j) (h : S.adjacent i j) : 0 ≤ S.sl j x := by
    by_cases hj : j ∈ T
    · have := hl _ hj;omega
    obtain ⟨⟨u,hu,hj'⟩,hn⟩ := h
    exact (bump_bound _ _).1.trans (he u hu j (extra_iff.mpr ⟨hj',hn,hj⟩))
  rcases hx with h|h
  · exact low_criterion h hg
  apply (S.sl_iff _).mpr;intro k
  obtain ⟨u,hu,ht⟩ := S.base_top i (S.row k)
  have hh := L.extra_count hu
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (extra S i T u).card by omega)
  let B := fun l => l=r ∧ S.sl r x = 0
  have hc : S.climb i B := by
    by_cases ha : S.sl r x=0
    · have ht' : S.climb i (fun j => j=r) := by
        by_contra hn
        have hh' := he u hu r hr
        simp [bump,h,hn,ha] at hh'
      obtain ⟨d,h₁,h₂,h₃⟩ := ht'
      exact ⟨d,h₁,h₂,fun j hj => h₃ _ hj.1⟩
    obtain ⟨d,h₁,h₂,_⟩ := S.reach hd i
    exact ⟨d,h₁,h₂,fun _ h => (ha h.2).elim⟩
  obtain ⟨d,hd',hh',he'⟩ := S.climb_chart hu hc
  rcases S.dominate _ ht (fun j hj hn => hg j ⟨⟨u,hu,hj⟩,hn⟩) (by omega) d
      (h.trans_le hh') (fun j hj hn => by
        obtain ⟨h₁,h₂⟩ := he' j hn hj
        by_cases hi : j ∈ T
        · exact h₁.trans (hl _ hi)
        have eq := L.sole hm hu hr (extra_iff.mpr ⟨hj,hn,hi⟩)
        have ho := hg j ⟨⟨u,hu,hj⟩,hn⟩
        rcases ho.eq_or_lt with e|e
        · rw [h₂ ⟨eq,eq ▸ e.symm⟩];exact ho
        omega) with h₁|h₁
  · exact sub_nonneg.mpr (h₁.trans (S.on_vertex _ _))
  exact sub_nonneg.mpr (h₁.trans (sub_nonneg.mp ((S.sl_iff _).mp hd' k)))

end Label

end Oda.Concrete.Smooth

