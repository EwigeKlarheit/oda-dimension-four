import K64

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def Fresh (S : Smooth V I) (i : I) (T : Finset I) :=
  ∀ v : V, S.level i v=0 → ∀ g, S.adjacent i g → g∉T → S.level g v≠0 →
    0<S.sl g (S.warp i v)
namespace Collar
variable {T : Finset I} (L : S.Collar i T)
include L

omit [Fintype I] L in
theorem fresh_adj (R : S.Fresh i T) (hi : S.level i v = 0) (hg : S.adjacent i g)
    (L : S.Collar i T) :
    0≤S.sl g (S.warp i v) ∧ (S.sl g (S.warp i v)=0 → S.level g v=0 ∨ g∈T) := by
  by_cases ha : g∈T
  · exact ⟨(L.warp_all hi ha).ge,fun _ => .inr ha⟩
  by_cases hh : S.level g v=0
  · exact ⟨(warp_hold hh hg.2).ge,fun _ => .inl hh⟩
  have hh' := R v hi g hg ha hh
  exact ⟨hh'.le,fun he => False.elim (hh'.ne he.symm)⟩

theorem fresh (R : S.Fresh i T) (v : V) (hg : g≠i) :
    0≤S.sl g (S.warp i v) ∧ (S.sl g (S.warp i v)=0 → S.level g v=0 ∨ g∈T) := by
  by_cases hi : S.level i v=0
  · by_cases hm : S.meet i g
    · exact fresh_adj R hi ⟨hm,hg⟩ L
    obtain ⟨u,hu,ht⟩ := S.base_top i (S.row g)
    have hw := opt hm hu (fun _ hk => (fresh_adj R hi hk L).1) (warp_zero hi) ht
    exact ⟨hw.le,fun he => False.elim (hw.ne he.symm)⟩
  rw [warp_eq hi]
  exact ⟨S.level_nonneg _ _,fun he => .inl he⟩

end Collar

end Oda.Concrete.Smooth

