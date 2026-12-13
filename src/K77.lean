import K76

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

omit [Fintype I] in
theorem Final.swap (H : S.Final i j) : S.Final j i := by
  intro g hj hi T L ht
  exact H _ hi hj T L ht.symm

theorem Final.no_four (H : S.Final i j) (hj : j≠g) {T : Finset I}
    (L : S.Collar g T) (hT : i∈T) (hm : T.card=4) : False :=
  H g (fun e=>L.omitRow (e ▸ hT)) hj T L (.inl hT) (L.four hm)

theorem Final.no_three (H : S.Final i j) (hj : j≠g) {T : Finset I}
    (L : S.Collar g T) (hT : i∈T) (hm : T.card=3) (E:Ends S g T v w h k)
    (hl : ∀x:L4, (∀l∈T,S.sl l x=0) → 0<S.sl h x+S.sl k x) : False :=
  H g (fun e=>L.omitRow (e ▸ hT)) hj T L (.inl hT) (L.three hm E hl)

theorem bare_of_final
    (old : ∀ {V} {S : Smooth V I} {i j z}, S.Near z i j → S.Final i j →
      ∀ v : V, ∀ h k, S.Board v i j h k → ∀ m x, S.Tight z i j h m x → S.Stroll i j h k x)
    (ins : ∀ {V} {S : Smooth V I} {i j z}, S.Near z i j → S.Final i j →
      ∀ v : V, ∀ h k, S.Board v i j h k → ∀ a b m : ℤ, 0<a → 0<b →
        S.Ask z i j h k a b m → S.Offer z i j h k a b m) : Bare I := by
  rintro V S z i j hz hne ⟨v,hi,hj⟩ hf
  obtain ⟨h,k,M⟩ := board_of hne hi hj
  exact M.two_tasks hz (old hz hf) (ins hz hf)

end Oda.Concrete.Smooth

