import J71

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar
variable {i j l h k : I} {v w : V} {x y d : L4} {t r b : ℤ}

open Walls
namespace Combo
variable {P : Pad} {u s : ℤ} (C : S.Combo z i j t r u s P)
include C

theorem settle (T : S.Twin z i j l b) (hu : u=2) (ha : 0 ≤ r) (hb : r ≤ 1+b*t)
    (old : ∀ v : V, ∀ h k, S.Board v i j h k →
      S.edgeAt i j u s h (bump S i h u) → S.freeLine i j t r h →
      ∃ m ≤ 1, S.edgeAt i j t r h m) : Split V z := by
  by_contra hn
  have chord (Q : S.Corner i j × Bool)
      (hc : P.critical (mirror z ∘ S.slot i j u) (S.slot i j t)
        (mirror z (S.slot i j u Q)))
      (hh : P.longSide (mirror z ∘ S.slot i j u) (mirror z (S.slot i j u Q))) :
      P.chordAt (S.slot i j t) (mirror z (S.slot i j u Q)) := by
    rcases Q with ⟨a,_|_⟩
    · obtain ⟨v,M⟩ := a.2
      obtain ⟨m,hm,he⟩ := old _ _ _ M (C.old a hh) (C.exposed hn a hc)
      exact C.from_old a hm he
    apply C.from_new
    rcases C.N.terrace.ht with ht|ht
    · obtain ⟨v,M⟩ := a.2
      obtain ⟨hf,h₁,h₂⟩ := C.new_ray a hh
      rw [hu] at hf h₁ h₂
      rw [ht];rw [ht,mul_one] at hb
      exact ⟨T.down_unit M hf h₂ ha hb,T.down_unit M.swap ((S.fee_sym i _ _ _).trans hf) h₁ ha hb⟩
    exact C.new_two (ht.trans hu.symm) a hh
  obtain ⟨p,hp,hq⟩ := C.point
  obtain ⟨x,hx,hy⟩ := P.addition_rim _ _ C.integral C.N.integral hp hq chord
  exact hn (C.split hx hy)

end Combo

end Oda.Concrete.Smooth

