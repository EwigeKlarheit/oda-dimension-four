import M81

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

theorem Turns.descend (H:Turns A U r (tip Q U l)) (O:Orders A U r Q):l<0:=by
  obtain ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩⟩:=H
  have h₁:=hy.2 _ hx.1
  have h₂:=O x ⟨hx.1,ha⟩ y ⟨hy.1,hb⟩
  rw[tip_at,tip_at] at h₁
  by_contra! he
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (hb.trans ha.le) he]

theorem Turns.ascend (H:Turns A U r (tip Q U l)) (O:Orders A U r (-Q)):0<l:=by
  obtain ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩⟩:=H
  have h₁:=hx.2 _ hy.1
  have h₂:=O x ⟨hx.1,ha⟩ y ⟨hy.1,hb⟩
  rw[AddMonoidHom.neg_apply,AddMonoidHom.neg_apply] at h₂
  rw[tip_at,tip_at] at h₁
  by_contra! he
  linarith only [h₁,h₂,mul_le_mul_of_nonpos_left (hb.trans ha.le) he]

omit [Fintype I] in
theorem FreeTone.flip (H:S.FreeTone i U Q F):S.FreeTone i U (-Q) F:=by
  rintro ⟨a,b,h⟩
  refine H ⟨a,-b,fun x hx=>?_⟩
  rw[h x hx,AddMonoidHom.neg_apply];ring

omit [Fintype I] in
theorem FreeTone.loud (H:S.FreeTone i U Q F) (h:l≠0) (s:ℝ) : S.Loud i (tip (braid Q F l) U s):=by
  by_contra! he
  unfold Loud at he; push Not at he
  refine H ⟨-s/l,-(1-l)/l,fun x hx=>?_⟩
  have h₁:=he x hx
  rw[tip_at,braid_at] at h₁
  field_simp
  linarith only [h₁]

end Oda.Concrete.Smooth

