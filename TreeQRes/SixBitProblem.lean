module

public import TreeQRes.DAGDefinitions

@[expose] public noncomputable section

namespace TreeQRes.SixBit

abbrev Input := Fin 6 → Bit
abbrev Wire := Var (Fin 6) (Fin 5)

def xorGate (a b c : Wire) : Matrix (Fin 6) (Fin 5) :=
  {{(a,1),(b,1),(c,0)}, {(a,1),(b,0),(c,1)},
   {(a,0),(b,1),(c,1)}, {(a,0),(b,0),(c,0)}}

def outputClauses : Matrix (Fin 6) (Fin 5) :=
  {{(.z,1),(.late 4,1)}, {(.z,0),(.late 4,0)}}

/-- Six original input bits, one universal choice z, and the original
five late XOR gates. Both proof models use these same 22 clauses. -/
def matrix : Matrix (Fin 6) (Fin 5) :=
  xorGate (.early 0) (.early 1) (.late 0) ∪
  xorGate (.late 0) (.early 2) (.late 1) ∪
  xorGate (.late 1) (.early 3) (.late 2) ∪
  xorGate (.late 2) (.early 4) (.late 3) ∪
  xorGate (.late 3) (.early 5) (.late 4) ∪ outputClauses

def problem : Problem (Fin 6) (Fin 5) Input where
  rows := fun i => LinearMap.proj i
  offsets := fun _ => 0
  target := ∑ i : Fin 6, LinearMap.proj i
  offset := 0
  matrix := matrix

end TreeQRes.SixBit
