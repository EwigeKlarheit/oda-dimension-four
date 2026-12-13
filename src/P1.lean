import M75

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {S : Smooth V I}
variable {i j h k g : I} {v : V} {x w z : L4} {H P Q J : L4 →+ ℤ} {t c d : ℤ}

/-! §40.3. Work in the actual unreflected section t = 0 or 1 of the
smooth four-dimensional presentation. H,P,Q,J are integral linear forms;
only differences from w matter. We need no assumption about a Hilbert
basis, edge generators, or normal fan of this section. -/

def OnLayer (S : Smooth V I) (i : I) (t : ℤ) (x : L4) : Prop :=
  Site V 1 x ∧ S.sl i x = t

structure LowChart (S : Smooth V I) (i : I) (t : ℤ) (w : L4)
    (H P Q J : L4 →+ ℤ) : Prop where
  slab : t = 0 ∨ t = 1
  base : S.OnLayer i t w
  min : ∀ x, S.OnLayer i t x → H x ≤ H w → x = w
  left : ∃ x, S.OnLayer i t x ∧ H x - H w = 1 ∧ Q x - Q w = 0
  right : ∃ x, S.OnLayer i t x ∧ H x - H w = 1 ∧ Q x - Q w = 1
  strip : ∀ x, S.OnLayer i t x → H x - H w = 1 →
    P x - P w + (Q x - Q w) = 0 ∧ P x - P w ≤ 0 ∧ Q x - Q w ≤ 1
  unit : ∃ e : L4, S.row i e = 0 ∧ P e + Q e = 1
  gain : ∀ x, S.OnLayer i t x → J w < J x → 0 < P x - P w ∧ 1 < Q x - Q w

namespace LowChart

/-- Two points with height one and different Q values span their plane.
If R vanishes on them, it vanishes on both directions. -/
theorem two_rows {a b c d A B C D U V : ℤ}
    (f : a*A+b*B=1)
    (u : a*C+b*D=0) (v : c*C+d*D=1)
    (r : a*U+b*V=0) (s : c*U+d*V=0) : U=0 ∧ V=0 := by
  have h : (a*d-b*c)*(A*D-B*C)=1 := by
    linear_combination (c*C+d*D)*f + v - (c*A+d*B)*u
  have hn : a*d-b*c≠0 := by
    intro h0; rw [h0,zero_mul] at h; contradiction
  have hu : (a*d-b*c)*U=0 := by linear_combination d*r - b*s
  have hv : (a*d-b*c)*V=0 := by linear_combination a*s - c*r
  exact ⟨(mul_eq_zero.mp hu).resolve_left hn, (mul_eq_zero.mp hv).resolve_left hn⟩

/-- Use the unimodular bottom frame, even at a singular first-section vertex. -/
structure Frame (S : Smooth V I) (i j h k : I) (v : V) (w : L4)
    (H : L4 →+ ℤ) : Prop where
  board : S.Board v i j h k
  pos : ∀ l, l ≠ i → 0 ≤ H (S.step v l)
  zj : S.sl j w = 0
  zh : S.sl h w = 0
  zk : S.sl k w = 0

variable (F : Frame S i j h k v w H)
include F

omit [Fintype I] in
theorem Frame.swap : Frame S i j k h v w H :=
  ⟨F.board.swap,F.pos,F.zj,F.zk,F.zh⟩

omit [Fintype I] in
theorem Frame.rotate : Frame S i h k j v w H :=
  ⟨F.board.rotate,F.pos,F.zh,F.zk,F.zj⟩

theorem Frame.eval (R : L4 →+ ℤ) (eq : S.sl i x = S.sl i w) :
    R x - R w = S.sl j x * R (S.step v j) + S.sl h x * R (S.step v h)
      + S.sl k x * R (S.step v k) := by
  have a := F.board.loss R x
  have b := F.board.loss R w
  rw [F.zj,F.zh,F.zk] at b
  rw [eq] at a
  unfold speed at a b
  linear_combination b - a

end LowChart

end Oda.Concrete.Smooth
