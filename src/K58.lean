import K57

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Board
variable (M : S.Board v i j h k)
include M

theorem two_strolls (A : S.Tight z i j h m x)
    (hs : ∀ w : V, ∀ l, S.Board w i j h l → S.Stroll i j h l x) : False := by
  obtain ⟨w,l,N,he,_⟩ := M.side_next
  obtain ⟨y,hy,hh,hk⟩ := hs _ _ M
  obtain ⟨u,hu,hh',hl⟩ := hs _ _ N
  have h : y=u := A.same hy hu hh hh'
  subst u
  apply M.tilt_forced A (S.sl k y-S.sl k x)
  intro d hd
  have slope (e) (ha : e∈S.plank i j 1 2) :
      S.sl l e-S.sl l x=(S.sl h e-S.sl h x)*S.speed v (S.row l) h-(S.sl k e-S.sl k x) := by
    have hh := M.axis_sl (ha.2.1.trans A.real.2.1.symm) (ha.2.2.trans A.real.2.2.symm) l
    unfold speed at *;rw [he] at hh;linarith only [hh]
  have hh' := hl _ hd
  rw [slope d hd,slope y hy,hh,add_sub_cancel_left,one_mul] at hh'
  exact (hk _ hd).antisymm (by linarith only [hh'])

theorem two_tasks (hz : S.Near z i j)
    (old : ∀ v : V, ∀ h k, S.Board v i j h k → ∀ m x, S.Tight z i j h m x → S.Stroll i j h k x)
    (ins : ∀ v : V, ∀ h k, S.Board v i j h k → ∀ a b m : ℤ, 0<a → 0<b →
      S.Ask z i j h k a b m → S.Offer z i j h k a b m) :
    S.MixedHit z i j := by
  have go (w : V) (h k : I) (N : S.Board w i j h k)
      (a m : ℤ) (ha : 0<a) (A : S.Ask z i j h k a 0 m) : S.Offer z i j h k a 0 m := by
    obtain ⟨n,rfl,H⟩ := A.axis ha
    apply Price.offer _ _ ha
    by_contra hn
    obtain ⟨x,T⟩ := H.tight N hz hn
    exact N.two_strolls T (fun _ _ U => old _ _ _ U n x T)
  apply M.request hz
  intro v h k N a b m ha hb he A
  rcases ha.eq_or_lt with rfl|ha
  · exact (go v k h N.swap b m (by omega) A.swap).swap
  rcases hb.eq_or_lt with rfl|hb
  · exact go v h k N a m ha A
  exact ins _ _ _ N a b m ha hb A

end Board

end Oda.Concrete.Smooth

