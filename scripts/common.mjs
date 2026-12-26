// What the scripts and the tests share.
import { createHash } from "node:crypto";
import { readFileSync } from "node:fs";

/** A text file with LF newlines: a Windows checkout with CRLF makes the same site and the same digests. */
export const readText = file => readFileSync(file, "utf8").replaceAll("\r\n", "\n");

export const sha256 = content => createHash("sha256").update(content).digest("hex");

/** One digest over named parts. Name and length frame each part: bytes that move from one to the next change it. */
export function digestOf(parts) {
  const digest = createHash("sha256");
  for (const [name, content] of parts) digest.update(`${name}\n${Buffer.byteLength(content)}\n`).update(content);
  return digest.digest("hex");
}

/** The words of a command line from a variable or an option; "a word in quotes" may hold spaces. */
export const words = line => (line.match(/"[^"]*"|\S+/g) ?? []).map(word => word.replaceAll('"', ""));
