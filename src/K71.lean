import K70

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

theorem retain (R : S.Fresh i T) (hh : h≠i) (hk : k≠i) (h₀ : S.meet h k) :
    (L.trim R).meet ⟨h,‹h≠i›⟩ ⟨k,‹k≠i›⟩ := by
  obtain ⟨v,hv,hv'⟩ := h₀
  exact ⟨⟨_,spread_mem S i v⟩,warp_hold hv ‹h≠i›,warp_hold hv' ‹k≠i›⟩

theorem remain (R : S.Fresh i T) (hh : h≠i) (hk : k≠i) (hz : S.Near z h k) :
    (L.trim R).Near z ⟨h,hh⟩ ⟨k,hk⟩ :=
  ⟨hz.wi,hz.wj,fun j=>hz.high j.val⟩

theorem return_one (R : S.Fresh i T) (hh : h≠i) (hk : k≠i) (ht : h∈T ∨ k∈T)
    (ha : 1≤t) (hb : 1≤s) (hx : x∈(L.trim R).plank ⟨h,hh⟩ ⟨k,hk⟩ t s) :
    x∈S.plank h k t s := by
  have hd (j) (hj : j≠i) : 0≤S.sl j x := ((L.trim R).sl_iff _).mp hx.1 ⟨j,hj⟩
  refine ⟨(S.sl_iff _).mpr ?_,hx.2⟩
  intro j
  by_cases hm : j=i
  · subst j
    have hu (l) (hl : l∈T) : S.sl l x≤1+S.sl i x := by
      rw [← L.sum]
      exact Finset.single_le_sum (fun l hl=> hd l (by rintro rfl;exact L.omitRow hl)) hl
    rcases ht with hh|hk
    · have h' : S.sl h x=t := hx.2.1
      have := hu h hh;omega
    have k' : S.sl k x=s := hx.2.2
    have := hu k hk;omega
  exact hd j hm

theorem return_hit (R : S.Fresh i T) (hh : h≠i) (hk : k≠i) (ht : h∈T ∨ k∈T)
    (hx : (L.trim R).MixedHit z ⟨h,hh⟩ ⟨k,hk⟩) : S.MixedHit z h k := by
  obtain ⟨x,hx,hy⟩ := hx
  exact ⟨x,L.return_one R hh hk ht (by omega) (by omega) hx,
    L.return_one R hh hk ht (by omega) (by omega) hy⟩

end Collar

end Oda.Concrete.Smooth

