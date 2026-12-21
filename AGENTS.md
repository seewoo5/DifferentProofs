# Commit authorship

When an AI assistant creates a commit in this repository, include a `Co-authored-by` Git trailer identifying the assistant. Use the assistant's established co-author email address and include the model name when known.

Examples for assistants used in this project:

```text
Co-authored-by: Codex <noreply@openai.com>
Co-authored-by: Claude Opus 5.5 <noreply@anthropic.com>
Co-authored-by: Gemini CLI <218195315+gemini-cli@users.noreply.github.com>
```

For Gemini CLI, the GitHub noreply address above is a [workaround documented in its issue tracker](https://github.com/google-gemini/gemini-cli/issues/12419). Use an official address if one is established.

For other assistants, use their documented attribution convention when available. Preserve existing co-author trailers and credit only assistants that contributed to the commit.
