import VersoBlueprint.RenderModel
import DifferentProofsBlueprint.ProofColor

/-!
# Proof colors in the dependency graph

A node declared with `proofColor := "#rrggbb"` is drawn in that color once its proof is complete
and sorry-free. VersoBlueprint draws every `blueprint_graph` from the project graph captured in
its render model (`blueprint_render_model%`), so the colors are applied to that model, in
`DifferentProofsBlueprintMain.lean`.
-/

namespace DifferentProofsBlueprint.Commands.Graph

open Lean
open Verso Doc Elab

private def hexNibble? (c : Char) : Option Nat :=
  if c.isDigit then
    some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then
    some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then
    some (c.toNat - 'A'.toNat + 10)
  else
    none

private def parseHexByte? (high low : Char) : Option Nat := do
  return 16 * (← hexNibble? high) + (← hexNibble? low)

private def parseHexColor? (color : String) : Option (Nat × Nat × Nat) := do
  match color.toList with
  | '#' :: r₁ :: r₂ :: g₁ :: g₂ :: b₁ :: b₂ :: [] =>
      return (← parseHexByte? r₁ r₂, ← parseHexByte? g₁ g₂, ← parseHexByte? b₁ b₂)
  | _ => none

private def fontColorForFill (fillColor : String) : String :=
  match parseHexColor? fillColor with
  | some (r, g, b) =>
      if 299 * r + 587 * g + 114 * b < 140000 then "#f8fafc" else "#0f172a"
  | none => "#0f172a"

private def withTooltip (node : Informal.Graph.NodeData) (message : String) :
    Informal.Graph.NodeData :=
  let tooltip? := some <|
    match node.visual.tooltip? with
    | some tooltip => tooltip ++ " | " ++ message
    | none => message
  { node with visual := { node.visual with tooltip? } }

private def recolorNode (colors : Lean.NameMap String) (node : Informal.Graph.NodeData) :
    Informal.Graph.NodeData :=
  match colors.get? node.label with
  | none => node
  | some color =>
      match node.proofStatus with
      | .formalizedWithAncestors =>
          withTooltip
            {
              node with
                visual := {
                  node.visual with
                    fillcolor := color
                    fontcolor := fontColorForFill color
                }
            }
            s!"Proof-complete custom color: {color}"
      | _ =>
          withTooltip node s!"Custom color {color} pending a complete, sorry-free proof"

/-- Recolor the project graph of a render model with the given proof colors. -/
def applyProofColors (colors : Array (Name × String)) (model : Informal.RenderModel) :
    Informal.RenderModel :=
  let colors : Lean.NameMap String := colors.foldl (fun m (label, color) => m.insert label color) {}
  { model with graph := { model.graph with nodes := model.graph.nodes.map (recolorNode colors) } }

/-- The proof colors registered by the imported chapters. -/
elab "proof_colors%" : term => do
  return toExpr (DifferentProofsBlueprint.ProofColor.all (← getEnv)).toArray

end DifferentProofsBlueprint.Commands.Graph
