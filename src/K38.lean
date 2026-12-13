import K37

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

open Label Oda.Concrete.Planar Walls
variable {i j h k g l : I} {v w : V} {x y d : L4} {t s a b c r : ℤ}

variable {n m d' : ℤ} {y₁ y₂ : V}

inductive View (S : Smooth V I) (z : L4) (v : V) (i j h k : I) : Prop
| common : S.PairedList i j h k → S.Margin z i j h k → View S z v i j h k
| flat (w : V) (g : I) (c d' : ℤ) : S.FlatTop v w i j h k g c d' → View S z v i j h k
| revflat (w : V) (g : I) (c d' : ℤ) : S.FlatTop v w j i h k g c d' → View S z v i j h k
| tilt (w : V) (g l : I) (r a b c d' : ℤ) : S.Bend v w i j h k g l r a b c d' → View S z v i j h k
| flip (w : V) (g l : I) (r a b c d' : ℤ) : S.Bend v w j i h k g l r a b c d' → View S z v i j h k

omit [Fintype I] in
theorem Cmp.switch (C : S.Cmp i j h k a b) : S.Cmp j i h k a b :=
  fun _ _ ht hs e => (C hs ht (by omega)).switch

omit [Fintype I] in
theorem View.switch (U : S.View z v i j h k) : S.View z v j i h k := by
  cases U with
  | common R C =>
    constructor
    · intro t s a b e h
      obtain ⟨m,n,P,hm,hn⟩ := R (by omega) h.switch
      exact ⟨m,n,P.switch,hm,hn⟩
    intro A B ha hb
    obtain ⟨a,b,P,he⟩ := C A B ha hb
    exact ⟨a,b,P.switch,he⟩
  | flat _ _ _ _ F => exact .revflat _ _ _ _ F
  | revflat _ _ _ _ F => exact .flat _ _ _ _ F
  | tilt _ _ _ _ _ _ _ _ B => exact .flip _ _ _ _ _ _ _ _ B
  | flip _ _ _ _ _ _ _ _ B => exact .tilt _ _ _ _ _ _ _ _ B

namespace Board
variable (M : S.Board v i j h k)
include M

theorem view (hz : S.Near z i j) (hp : S.Pos i j h k 1 1 0 0)
    (hn : ¬ S.Pos i j h k 1 2 0 0) : S.View z v i j h k := by
  obtain ⟨u,w,g,l,r,m,e,a,b,c,d',G⟩ := M.gate hp hn
  by_cases hm : m=1
  · rcases G.thin hm with B|B
    · exact .tilt _ _ _ _ _ _ _ _ B
    exact .flip _ _ _ _ _ _ _ _ B
  have := G.length
  rcases G.long (by omega) hp with F|T
  · exact .flat _ _ _ _ F
  exact .common (T.common hz).1 (T.common hz).2

theorem portrait (hz : S.Near z i j) : S.View z v i j h k := by
  by_cases hp : S.Pos i j h k 1 1 0 0
  · by_cases hx : S.Pos i j h k 1 2 0 0
    · by_cases hy : S.Pos i j h k 2 1 0 0
      · have hv : S.Cmp i j h k 0 0 := by
          intro t s ht hs e
          rcases (show (t=1 ∧ s=2) ∨ (t=2 ∧ s=1) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
          · exact hx
          exact hy
        exact .common (fun _ _ _ _ _ hp => ⟨0,0,hv,hp.nn.2.2⟩)
          (hv.margin (by have := hz.high h;omega) (by have := hz.high k;omega))
      exact (M.switch.view hz.switch hp.switch (fun hp=> hy hp.switch)).switch
    exact M.view hz hp hx
  exact .common (M.unit_triangle hz hp).1 (M.unit_triangle hz hp).2

theorem clearance (hz : S.Near z i j) : S.Clearance z i j h k := by
  cases M.portrait hz with
  | common _ C => exact C.clearance
  | flat _ _ _ _ F => exact F.clearance hz
  | revflat _ _ _ _ F => exact (F.clearance hz.switch).switch
  | tilt _ _ _ _ _ _ _ _ B => exact B.clearance hz
  | flip _ _ _ _ _ _ _ _ B => exact (B.clearance hz.switch).switch

end Board

end Oda.Concrete.Smooth

