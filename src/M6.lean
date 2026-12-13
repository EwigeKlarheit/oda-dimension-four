import M5

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

theorem Team.only [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (F:S.Contact i N T a x):x=X a:=by
  ext j
  generalize eh:(x j-X a j).natAbs=m
  induction m using Nat.strong_induction_on generalizing x with
  | h m ih =>
    by_contra hne
    obtain ⟨y,G,hy⟩:=A.pair h₀ F
    have he:y j+y j=x j+X a j:=congrFun hy j
    have :=ih (y j-X a j).natAbs (by omega) G rfl
    omega

theorem Team.weak [Fintype α] (A:S.Team z i B N T X) (h₀:Fintype.card α=8)
    (hx:S.sl i x=0) (he:∀l,N l x≤T l) : ∃a,x=X a:=by
  obtain ⟨_,_,_,_,M⟩:=S.basis_at i
  obtain ⟨a,ha⟩:=A.codes h₀ M x
  obtain ⟨m,hm,h⟩:=M.middle hx (A.hit a).fit.1 ha.symm
  have eq(l):N l m+N l m=N l x+N l (X a):=by rw [←map_add,h,map_add]
  have ff:S.Fit i N T a m:=by
    refine ⟨hm,?_⟩
    intro l hl;have :=eq l;have :=he l;have :=(A.hit a).fit.2 l hl;omega
  have hh:N a m=T a:=by
    have :=eq a;have :=he a;have :=(A.hit a).eq;have :=A.bars.lower ff;omega
  rw [A.only h₀ (show S.Contact i N T a m from ⟨ff,hh⟩)] at h
  exact ⟨a,add_right_cancel h.symm⟩

end Oda.Concrete.Smooth

