import K102

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

def LevelCorner (S:Smooth V I) (z:L4) := ∀ {v w:V} {i j h k g l:I} {r a c d':ℤ},
    S.Near z i j → S.Bend v w i j h k g l r a 0 c d' → 1≤a → 1≤c → 1≤d' → r≤c →
    S.SumHit j i h k

def LevelShelf (S:Smooth V I) (z:L4) := ∀ {v w:V} {i j h k g:I} {c d':ℤ},
    S.Near z i j → S.FlatTop v w i j h k g c d' → 1≤c → 1≤d' → S.SumHit j i h k

namespace Bend
variable (B : S.Bend v w i j h k g l r a b c d')
include B

theorem from_x (hz:S.Near z i j) (H:S.LevelCorner z) : S.NewRay z j i h k := by
  intro p q m hp hq A
  obtain ⟨ha,hc⟩ := B.force_x hz hp hq A
  obtain ⟨hb,hd⟩ := B.swap.force_x hz hq hp A.swap
  apply A.from_units B.base.switch hp hq hz.switch
    (B.unit_x ha hc).switch (B.swap.unit_x hb hd).swap.switch
  rcases (B.positive hz).1 with ha'|hb'
  · exact B.fixed_one hz ha' hb hc hd (fun e hr=>H hz (e ▸ B) ha' hc hd hr)
  exact (B.swap.fixed_one hz hb' ha hd hc (fun e hr=>H hz (e ▸ B.swap) hb' hd hc hr)).swap

theorem at_y (hz:S.Near z i j) (H:S.LevelCorner z) : S.NewRay z i j h k := by
  rcases B.rate.eq_or_lt with he|he
  · exact (B.reverse he.symm).from_x hz.switch H
  exact B.from_y hz he

end Bend

end Oda.Concrete.Smooth

