import K75

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

theorem three (hm:T.card=3) (E:Ends S i T v w h k)
    (hl : ∀x:L4, (∀g∈T,S.sl g x=0) → 0<S.sl h x+S.sl k x) : S.Fresh i T := by
  rintro u hu g ⟨⟨r,hr,hg⟩,hne⟩ ht hn
  have hh := L.extra_count hu
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (extra S i T u).card by omega)
  have he := warp_hold (extra_iff.mp hp).1 (extra_iff.mp hp).2.1
  have hl' := hl _ (fun _ ht=>L.warp_all hu ht)
  have hpg : p≠g := by rintro rfl;exact hn (extra_iff.mp hp).1
  have hp' := L.cover_ends hm E hu hp
  have hg' := L.cover_ends hm E hr (extra_iff.mpr ⟨hg,hne,ht⟩)
  rcases hp' with rfl|rfl <;> rcases hg' with rfl|rfl <;> first | contradiction | omega

end Collar

end Oda.Concrete.Smooth

