import Mathlib

open SimpleGraph

def GervacioVertexIdentitySwitches.seidelSwitch {V : Type}
    (G : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ (G.Adj x y ↔ (x ∈ S ↔ y ∈ S))
  symm := ⟨fun x y h => ⟨h.1.symm, (G.adj_comm y x).trans (h.2.trans Iff.comm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def GervacioVertexIdentitySwitches.IsVertexISS {V : Type}
    (G : SimpleGraph V) (x : V) : Prop :=
  Nonempty (GervacioVertexIdentitySwitches.seidelSwitch G {x} ≃g G)

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V),
    (∀ x, GervacioVertexIdentitySwitches.IsVertexISS G x) ↔ Fintype.card V = 1
