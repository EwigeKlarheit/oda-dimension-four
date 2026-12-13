import M75

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

variable {i j h k : I} {v : V} {x y d : L4} {c : Bool}
variable {α β : Type*} {B : α → Bool} {N : α → L4 →+ ℤ} {T : α → ℤ} {X : α → L4}
variable {a b : α} {n : L4 →+ ℤ} {t : ℤ}

abbrev Tone := L4 →+ ℝ
variable {U V₁ V₂ W₁ W₂ Q F G : Tone} {r s l : ℝ} {A E : Set L4}

def Above (A:Set L4) (U:Tone) (r:ℝ) := {x∈A | r < U x}
def Below (A:Set L4) (U:Tone) (r:ℝ) := {x∈A | U x ≤ r}

structure Rise (A:Set L4) (U:Tone) (r:ℝ) : Prop where
  fin : A.Finite
  top : (Above A U r).Nonempty
  bot : (Below A U r).Nonempty

def Orders (A:Set L4) (U:Tone) (r:ℝ) (Q:Tone) :=
  ∀x∈Above A U r, ∀y∈Below A U r,Q y<Q x

def Summit (A:Set L4) (Q:Tone) (x:L4) := x∈A ∧ ∀y∈A,Q y≤Q x

def Turns (A:Set L4) (U:Tone) (r:ℝ) (Q:Tone) :=
  (∃x,Summit A Q x ∧ r<U x) ∧ ∃y,Summit A Q y ∧ U y≤r

def tip (Q U:Tone) (s:ℝ) : Tone := Q+s • U

theorem tip_at (Q U:Tone) (s:ℝ) (x:L4) : tip Q U s x=Q x+s*U x:=rfl

theorem orders_self (A:Set L4) (U:Tone) (r:ℝ): Orders A U r U :=
  fun _ hx _ hy=>hy.2.trans_lt hx.2

namespace Rise
variable (H:Rise A U r)

def hi : Finset L4 := (H.fin.subset (show Above A U r⊆A from fun _ h=>h.1)).toFinset
def lo : Finset L4 := (H.fin.subset (show Below A U r⊆A from fun _ h=>h.1)).toFinset

theorem hi_mem : x ∈ H.hi ↔ x ∈ Above A U r := Set.Finite.mem_toFinset _
theorem lo_mem : x ∈ H.lo ↔ x ∈ Below A U r := Set.Finite.mem_toFinset _

theorem high : H.hi.Nonempty := Set.Finite.toFinset_nonempty _ |>.mpr H.top
theorem low : H.lo.Nonempty := Set.Finite.toFinset_nonempty _ |>.mpr H.bot

def slope (Q:Tone) := H.hi.inf' H.high fun x=> H.lo.sup' H.low fun y=>(Q y-Q x)/(U x-U y)

end Rise

end Oda.Concrete.Smooth

