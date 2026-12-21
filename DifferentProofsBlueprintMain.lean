import VersoManual
import VersoBlueprint.PreviewManifest
import DifferentProofsBlueprint.Blueprint

open Verso Doc
open Verso.Genre Manual

def main (args : List String) : IO UInt32 :=
  Informal.PreviewManifest.blueprintMainWithPreviewData
    (%doc DifferentProofsBlueprint.Blueprint)
    args
    (extensionImpls := by exact extension_impls%)
    (model := DifferentProofsBlueprint.Commands.Graph.applyProofColors proof_colors%
      blueprint_render_model%)
