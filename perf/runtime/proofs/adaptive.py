"""Generate an explicit two-loop version of an existing repeated marking probe."""


def version(src, threshold):
    # A separate single-loop helper remains eligible for scatter. Keep the
    # original inner loop in its outer loop for the scalar policy on AVX-512.
    text = src.read_text()
    size = {"sweep": 32768, "periods": 16384}[src.stem]
    array = "samples" if src.stem == "sweep" else "due"
    start = text.index("        let mut j = step;")
    end = text.index("        }\n", start) + len("        }\n")
    body = text[start:end]
    helper = f"""fn mark({array}: &mut [u32; {size}], step: u32) needs(@(step <= {threshold})) {{
{body}}}

"""
    return helper + text[:start] + f"""        if step <= {threshold} {{
            mark(&mut {array}, step);
        }} else {{
{body}        }}
""" + text[end:]
