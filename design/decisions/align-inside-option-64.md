# An `Option` around an aligned pointer takes 64 bytes

- **Aliases:** —
- **Date (UTC):** 2027-01-02
- **Rules or area:** `layout.enum`, `layout.enum.spare`, `layout.repr.align`
- **Source:** Nikhil in the [Proverb project chat](https://claude.ai/code/project/chan_01PojbHFfmxUBJZDrzNopZAH?thread=cmsg_01PojbHFfmxUBJZDrzNopZAHXzV8CCC9hh756azTJbWM2s), “yep” to Claude’s question whether the accepted example `align-inside-option` may expect 64 bytes instead of 128
- **Serves:** [RFC 0212](../rfcs/0212-spare-values.md)
- **Recorded in:** [issue spare-values-build](../../issues/spare-values-build.md), `litmus/layout-repr/align-inside-option.accept.prvb`. A struct aligned to 64 that holds a pointer has the spare value of the pointer, so an `Option` of it needs no tag.
- **Audit:** Changes the expected size in an example of RFC 0111. The rule of RFC 0111 stays.
